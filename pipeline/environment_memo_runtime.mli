(* Distributed under the terms of the MIT license. *)
(** Persistent, local memo stores. The extracted source indices bind entries
    to one declaration/universe/context scope. Lookups use exact representation
    equality, and preserve the source list's newest-first order per key. *)
type t
val empty : t
val add : TemplateEnvironmentMemoTypes.TemplateEnvironmentMemoTypes.entry -> t -> t
val lookup : TemplateEnvironmentMachine.TemplateEnvironmentMachine.configuration -> t ->
 TemplateEnvironmentMemoTypes.TemplateEnvironmentMemoTypes.entry option
