From MetaRocq.PCUIC Require Import PCUICAst.

Module Type MT.
Definition cdef : Type := unit.
 Inductive A (n : term) : Type := a : cdef -> A n.
 Inductive B (n : term) : Type := b x : A x -> B n.
End MT.
Module M.
Definition cdef : Type := unit.
 Inductive A (n : term) : Type := a : cdef -> A n.
 Inductive B (n : term) : Type := b x : A x -> B n.
End M.
Module C <: MT := M.
