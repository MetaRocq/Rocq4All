# Recursion interfaces

This directory owns the public recursion contracts. Implementations and their
correctness proofs remain in the guard, positivity, and eliminator folders.

## PCUIC

- `pcuic/theories/PCUICGuardSpecification.v`: preservation laws for guards and their typing
  obligations.
- `Common.EnvironmentTyping`: abstract positivity stability laws.

## Template

- `safechecker/theories/TemplateGuardSpecification.v`: Template guard interfaces and correspondence with
  the PCUIC guard.
- `TemplatePositivityCoincideSpecification.v`: Template/PCUIC positivity correspondence.

## Model

- `ModelPositivitySpecification.v`: certified inductive interpretations.
- `ModelGuardSpecification.v`: rejection of cofixpoints and unique semantic
  solutions for accepted fixpoints.

## Eliminators

- `EliminatorSpecification.v`: the full syntactic eliminator contract and its
  modular proof interface.
- `EliminatorGuardAcceptsSpecification.v`: guard acceptance of generated eliminators.

## Shared definitions and assembly

`RecursionHelpers.v` holds concrete PCUIC/Template aliases and syntax helpers.
`RecursionSpecification.v` assembles the full dependent certificate for a
chosen positivity checker and guard, using one shared model interpretation.
