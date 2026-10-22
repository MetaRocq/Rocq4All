From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
Check (fun (u : Instance.t) (m : mutual_inductive_body) => u == abstract_ind_instance m).
Check (fun (l l' : list term) => l == l').
