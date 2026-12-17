open Ast0
open Kernames
open PCUICPrimitive
open Reflect
open ReflectEq
open TemplateBasicAst
open Universes0

val lazy_forallb2 : ('a1 -> 'a2 -> bool) -> 'a1 list -> 'a2 list -> bool

val eqb_template_term : term -> term -> bool
