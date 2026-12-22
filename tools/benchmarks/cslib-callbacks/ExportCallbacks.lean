import Export
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Cslib }] {} 0
  let targets : List Name := [
    `String.instInhabited, `Cslib.Mech.Expr.rec, `Cslib.Languages.Mech.Expr.rec,
    `Cslib.Mech.FunCallEval.EvalExpr.rec, `Cslib.StatefulProcesses.Process.rec]
  for name in targets do
    unless (env.find? name).isSome do
      throw <| IO.userError s!"Missing original declaration: {name}"
  M.run env do
    initState env
    dumpMetadata
    for name in targets do dumpConstant name
