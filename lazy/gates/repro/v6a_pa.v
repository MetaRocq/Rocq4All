(* WP-V6a S4: the review surface.  Print Assumptions of the two concrete
   verdict theorems and of the term-level one (FINAL.md §3/§4).  Run from
   lazy/ with the flags of _RocqProject:
     rocq c $(grep '^-R\|^-Q' _RocqProject | tr '\n' ' ') -w -notation-overridden gates/repro/v6a_pa.v *)
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.Lazy Require ValueDriverLazy ValueDriverEager.
Print Assumptions ValueDriverLazy.template_direct_verdict_lazy.
Print Assumptions ValueDriverEager.template_direct_verdict_eager.
Print Assumptions TemplateConversionVerdicts.TemplateConversionCompleteness.template_direct_verdict.
