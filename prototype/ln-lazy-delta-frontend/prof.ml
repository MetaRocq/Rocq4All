let t0 = Unix.gettimeofday ()
let start = try float_of_string (Sys.getenv "DBG_PROF") with _ -> 1e9
let touch () = ()
let hot = ref false
let iv = try float_of_string (Sys.getenv "DBG_PROF_IV") with _ -> 0.5
let () =
  if start < 1e8 then begin
    Sys.set_signal Sys.sigprof (Sys.Signal_handle (fun _ ->
      let now = Unix.gettimeofday () -. t0 in
      if now >= start && !hot then begin
        let cs = Printexc.get_callstack 3000000 in
        Printf.eprintf "STACK %.1f\n%s\n%!" now (Printexc.raw_backtrace_to_string cs) end));
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = iv; Unix.it_value = iv })
  end

let contains s sub = let n=String.length s and m=String.length sub in
  let rec go i = i+m<=n && (String.sub s i m = sub || go (i+1)) in go 0
let show : (Obj.t -> string) ref = ref (fun _ -> "?")
