let pt=ref 0. and pn=ref 0 and pa=ref 0
let ()=at_exit(fun()->let r,h,g=Oracle_memo.stats()in Printf.printf "ORACLE requests=%d hits=%d registrations=%d (%.2fs) comparisons=%d declined=%d (%.2fs) probes=%d answered=%d (%.2fs)\n%!" r h g !Oracle_memo.registration_seconds !Oracle_memo.comparisons !Oracle_memo.declined !Oracle_memo.comparison_seconds !pn !pa !pt)
let force p=Syntax_sharing.with_scope(fun()->Whnf_memo.with_scope(fun()->p.Partial.value(Obj.repr())))
let stage name f=let t=Unix.gettimeofday()in let r=f()in Printf.printf "STAGE %S %.6f\n%!"name(Unix.gettimeofday()-.t);r
exception Case_timeout
let ()=
 
 Printexc.record_backtrace true;
 let raw=stage "exact original import (dependency proofs not checked)"(fun()->
  if Sys.file_exists Sys.argv.(2)then(let ch=open_in_bin Sys.argv.(2)in let e:Ast.Env.global_env=Marshal.from_channel ch in close_in ch;e)
  else(let resolved=match LeanStream.parse_resolve_lean(Byte_string.read_snapshot Sys.argv.(1))with Some x->x|_->failwith"parse"in
   let e=match force(LeanImport.resolved_import resolved)with LeanTranslate.ImportOk e->e|_->failwith"translate"in let ch=open_out_bin Sys.argv.(2)in Marshal.to_channel ch e [];close_out ch;e))in
 if Array.length Sys.argv>4 && Sys.argv.(4)="prepare"then()else begin
 let canonical=stage "canonical dependency views (not proof replay)"(fun()->TemplateKernelView.kernel_decls_view raw.Ast.Env.universes raw.Ast.Env.retroknowledge raw.Ast.Env.declarations)in
 let rec find name raws views=match raws,views with
 |(kn,Ast.Env.ConstantDecl c)::_,_::tail when Byte_string.to_string(snd kn)=name->kn,c,tail
 |_::rs,_::vs->find name rs vs|_->failwith("target missing: "^name)in
 let names=if String.length Sys.argv.(3)>6 && String.sub Sys.argv.(3) 0 6="every:" then (let k=int_of_string(String.sub Sys.argv.(3) 6 (String.length Sys.argv.(3)-6)) in let i=ref 0 in Stdlib.List.filter_map(fun (kn,d)->match d with Ast.Env.ConstantDecl c when c.Ast.Env.cst_body<>None->incr i;if !i mod k=0 then Some(Byte_string.to_string(snd kn)) else None|_->None) raw.Ast.Env.declarations) else (String.split_on_char '\000' (Byte_string.to_string(Byte_string.read_snapshot Sys.argv.(3)))|>Stdlib.List.filter(fun x->x<>""))in
 Sys.set_signal Sys.sigalrm(Sys.Signal_handle(fun _->raise Case_timeout));
 Stdlib.List.iteri(fun index name->Printf.printf"BEGIN %d %S\n%!"index name;let started=Unix.gettimeofday()in ignore(Unix.alarm (try int_of_string(Sys.getenv "CASE_SECONDS") with _->60));
  (try let kn,c,prefix=find name raw.Ast.Env.declarations canonical in
   let u=c.Ast.Env.cst_universes in let levels=TemplateDirectUniverseLevels.direct_ext_levels raw.Ast.Env.universes u in
   let prep=UniversesDec.prepare_universes(TemplateDirectUniverseLevels.direct_ext_constraints raw.Ast.Env.universes u)in
   let univs=TemplateConversion.template_prepared_universes prep raw.Ast.Env.retroknowledge(TemplateConversion.template_summary_of prefix)in
   let valid_sort=TemplateDirectUniverseLevels.direct_sortb true levels in let valid_instance=TemplateDirectCheck.direct_prepared_instanceb levels prep in
   let signatures=TemplateDirectConversionModel.completed_direct_signatures prefix in
   let guard=TemplateGuardSpecification.template_recursive_guard Driver.executable_template_guard raw.Ast.Env.universes u raw.Ast.Env.retroknowledge(TemplateStaged.stage_completed prefix)in
   let backend=TemplateNatContextStage.arithmetic_worker_driver TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance guard in
   let backend=match Sys.getenv_opt"PERF_DRIVER"with
   |Some"no-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun _->false)}
   |Some"no-native"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun _->false);template_backend_conversion_probe=(fun _ _ _->Partial.p_ret None)}
   |_->backend in
   let backend=let probe=backend.TemplateConversionTwoContexts.template_backend_conversion_probe in {backend with TemplateConversionTwoContexts.template_backend_conversion_probe=(fun g t u->let p=probe g t u in {p with Partial.value=(fun r->incr pn;let s=Unix.gettimeofday()in let x=p.Partial.value r in pt:= !pt+.Unix.gettimeofday()-.s;if not(Obj.is_int(Obj.repr x))then incr pa;x)})} in
   let infer=TemplateDirectCheckEliminations.template_direct_infer_terms prefix univs signatures backend valid_sort valid_instance guard in
   let reference={Partial.defined=(Partial.p_ret ()).Partial.defined;value=(fun _->
     let typ=(infer c.Ast.Env.cst_type []).Partial.value(Obj.repr())in
     let sorted=(TemplateDirectCheck.direct_sort(Obj.magic prefix)univs backend [](Partial.p_ret typ)).Partial.value(Obj.repr())in
     if not(Stdlib.Option.is_some typ && Stdlib.Option.is_some sorted)then None else
     let expected=TemplateDirectCheckEliminations.direct_cast_view prefix signatures valid_instance c.Ast.Env.cst_type in
     match c.Ast.Env.cst_body with None->Some(Obj.repr())|Some body->
     (match (TemplateDirectCheckEliminations.direct_check_with prefix univs signatures backend valid_instance infer body [] expected).Partial.value(Obj.repr()) with Some _->Some(Obj.repr())|None->None))}in
   let type_seconds=0. in Printf.printf "TYPE_SECONDS %.6f\n%!" type_seconds;let t=Unix.gettimeofday()in
   let answer=force(R160tc.constant(Obj.repr prefix)(Obj.repr univs)(Obj.repr valid_sort)(Obj.repr valid_instance)(Obj.repr guard)kn(Obj.repr c)(fun()->Obj.repr())reference)in
   ignore(Unix.alarm 0);Printf.printf"RESULT %d %s %.6f %.6f %.6f\n%!"index(if Stdlib.Option.is_some answer then"accepted"else"declined")type_seconds(Unix.gettimeofday()-.t)(Unix.gettimeofday()-.started)
  with Case_timeout->ignore(Unix.alarm 0);Printf.printf"RESULT %d timeout 0 0 %.6f\n%!"index(Unix.gettimeofday()-.started)
  |e->ignore(Unix.alarm 0);Printf.printf"RESULT %d error 0 0 %.6f %S\n%!"index(Unix.gettimeofday()-.started)(Printexc.to_string e));Gc.full_major())names end
