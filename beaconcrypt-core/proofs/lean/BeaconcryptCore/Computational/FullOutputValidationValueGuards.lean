-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation
import Lean.Elab.Command
import Lean.Meta.InferType
import Lean.Util.FoldConsts
/-! Compiled-value controls for the concrete full-output construction and its separate resource witnesses. The type-aware value walk excludes declaration types, nested annotations, type-valued arguments, and discarded computations; computational definitions and used proof arguments remain visible. These controls cover the local and prepared pilots, not unfinished public-adapter endpoints. -/
open Lean Elab Command
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.FullOutputValidationValueGuards

private def declarationValue? : ConstantInfo → Option Expr
  | .defnInfo declaration => some declaration.value
  | .thmInfo declaration => some declaration.value
  | .opaqueInfo declaration => some declaration.value
  | _ => none

/-- A proof value cannot be a type. Checking that first avoids reducing a dependent proposition's concrete controller execution merely to recognize a value position. Other expressions still use the full type predicate. -/
private def isTypeValue (expression : Expr) : MetaM Bool := do
  if ← Meta.isProof expression then return false
  Meta.isType expression

private partial def valueHead (expression : Expr) : Expr :=
  match expression with
  | .mdata _ body => valueHead body
  | .letE _ _ value body _ => valueHead (body.instantiate1 value)
  | _ => expression.headBeta

private abbrev FormalLivenessCache := Std.HashMap Expr Bool

/-- Binder liveness excludes annotations and discarded local computations before inspecting application arguments. -/
private partial def usesValueVariable (memo : IO.Ref FormalLivenessCache) (expression : Expr) (variableId : FVarId) : MetaM Bool := do
  if !expression.containsFVar variableId then return false
  let expression := Expr.betaRev expression.getAppFn expression.getAppRevArgs true
  match expression with
  | .lam binderName type body info =>
    Meta.withLocalDeclNoLocalInstanceUpdate binderName info type fun boundValue =>
      usesValueVariable memo (body.instantiate1 boundValue) variableId
  | .letE _ _ value body _ => usesValueVariable memo (body.instantiate1 value) variableId
  | .mdata _ body => usesValueVariable memo body variableId
  | .forallE .. | .sort .. => return false
  | _ =>
    if ← isTypeValue expression then return false
    match expression with
    | .fvar actual => return actual == variableId
    | .app .. =>
      let function := expression.getAppFn
      if ← usesValueVariable memo function variableId then return true
      let environment ← getEnv
      let mut shape := match function with
        | .const declName _ => (environment.find? declName).bind declarationValue?
        | _ => none
      for argument in expression.getAppArgs do
        match shape.map valueHead with
        | some (.lam binderName type body info) =>
          if argument.containsFVar variableId then
            if !(← isTypeValue argument) then
              let formal := Expr.lam binderName type body info
              let live ← match (← memo.get)[formal]? with
                | some live => pure live
                | none => do
                  -- A recursive-only cycle cannot establish a real use. The provisional false is conservative.
                  memo.modify fun values => values.insert formal false
                  let live ← Meta.withLocalDeclNoLocalInstanceUpdate binderName info type fun boundValue =>
                    usesValueVariable memo (body.instantiate1 boundValue) boundValue.fvarId!
                  memo.modify fun values => values.insert formal live
                  pure live
              if live then
                if ← usesValueVariable memo argument variableId then return true
          shape := some (body.instantiate1 argument)
        | _ =>
          if ← usesValueVariable memo argument variableId then return true
          shape := none
      return false
    | .proj _ _ body => usesValueVariable memo body variableId
    | _ => return false

/-- Raw value references include type positions and are used only as a conservative search prefilter. Each declaration is scanned at most once per command. -/
private abbrev RawGraph := Std.HashMap Name (Array Name)

private partial def rawValueGraph (environment : Environment) (pending : List Name)
    (visited : Std.HashSet Name) (graph : RawGraph) : RawGraph :=
  match pending with
  | [] => graph
  | currentName :: remaining =>
    if visited.contains currentName then rawValueGraph environment remaining visited graph else
    let visited := visited.insert currentName
    let dependencies := match (environment.find? currentName).bind declarationValue? with
      | none => #[]
      | some value => value.getUsedConstants
    rawValueGraph environment (dependencies.toList ++ remaining) visited (graph.insert currentName dependencies)

private partial def reverseReachable (parents : Std.HashMap Name (List Name)) (pending : List Name)
    (visited : Std.HashSet Name) : Std.HashSet Name :=
  match pending with
  | [] => visited
  | currentName :: remaining =>
    if visited.contains currentName then reverseReachable parents remaining visited else
    reverseReachable parents ((parents[currentName]?.getD []) ++ remaining) (visited.insert currentName)

/-- Membership here can only request a type-aware visit; it never establishes a successful dependency check. The reverse closure caches the possible targets for every raw-reachable declaration. -/
private def rawCandidates (graph : RawGraph) (targets : List Name) : Std.HashSet Name :=
  let parents := graph.toList.foldl (fun parents entry =>
    entry.2.foldl (fun parents dependency =>
      parents.insert dependency (entry.1 :: (parents[dependency]?.getD []))) parents)
    ({} : Std.HashMap Name (List Name))
  reverseReachable parents targets {}

/-- A fresh visited set bounds each pure scan on shared expression DAGs. Expr equality preserves the supported value syntax even when binder names/annotations are ignored. No Meta/type classification establishes a candidate here. -/
private partial def valueCandidateWork (possible : Std.HashSet Name) (pending : List Expr)
    (seen : Std.HashSet Expr) : Bool :=
  match pending with
  | [] => false
  | expression :: remaining =>
    if seen.contains expression then valueCandidateWork possible remaining seen else
    let seen := seen.insert expression
    match expression with
    | .const dependencyName _ => if possible.contains dependencyName then true else valueCandidateWork possible remaining seen
    | .app function argument => valueCandidateWork possible (function :: argument :: remaining) seen
    | .proj _ _ body | .mdata _ body | .lam _ _ body _ =>
      valueCandidateWork possible (body :: remaining) seen
    | .letE _ _ value body _ => valueCandidateWork possible (value :: body :: remaining) seen
    | .forallE .. | .sort .. | .bvar .. | .fvar .. | .mvar .. | .lit .. =>
      valueCandidateWork possible remaining seen

/-- A conservative value-syntax prefilter: annotations/type syntax cannot establish value dependencies; dead let values and type-valued arguments may overinclude. A positive result only requests the unchanged type-aware walker. -/
private def hasValueCandidate (possible : Std.HashSet Name) (expression : Expr) : Bool :=
  valueCandidateWork possible [expression] {}

private partial def valueConstants (memo : IO.Ref FormalLivenessCache) (possible : Std.HashSet Name) (expression : Expr)
    (found : Std.HashSet Name) : MetaM (Std.HashSet Name) := do
  if !(hasValueCandidate possible expression) then return found
  let expression := Expr.betaRev expression.getAppFn expression.getAppRevArgs true
  match expression with
  | .letE _ _ value body _ => valueConstants memo possible (body.instantiate1 value) found
  | .mdata _ body => valueConstants memo possible body found
  | .lam binderName type body info =>
    Meta.withLocalDeclNoLocalInstanceUpdate binderName info type fun boundValue => valueConstants memo possible (body.instantiate1 boundValue) found
  | .forallE .. | .sort .. => return found
  | _ =>
    if ← isTypeValue expression then return found
    match expression with
    | .const dependencyName _ => return found.insert dependencyName
    | .app .. =>
      let function := expression.getAppFn
      let mut found ← valueConstants memo possible function found
      let environment ← getEnv
      let mut shape := match function with
        | .const dependencyName _ => (environment.find? dependencyName).bind declarationValue?
        | _ => none
      for argument in expression.getAppArgs do
        match shape.map valueHead with
        | some (.lam dependencyName type body info) =>
          if hasValueCandidate possible argument then
            if !(← isTypeValue argument) then
              let formal := Expr.lam dependencyName type body info
              let live ← match (← memo.get)[formal]? with
                | some live => pure live
                | none => do
                  -- A recursive-only cycle cannot establish a real use. The provisional false is conservative.
                  memo.modify fun values => values.insert formal false
                  let live ← Meta.withLocalDeclNoLocalInstanceUpdate dependencyName info type fun boundValue =>
                    usesValueVariable memo (body.instantiate1 boundValue) boundValue.fvarId!
                  memo.modify fun values => values.insert formal live
                  pure live
              if live then found ← valueConstants memo possible argument found
          shape := some (body.instantiate1 argument)
        | _ =>
          found ← valueConstants memo possible argument found
          shape := none
      return found
    | .proj _ _ body => valueConstants memo possible body found
    | _ => return found

private partial def valueClosure (memo : IO.Ref FormalLivenessCache) (environment : Environment) (possible required : Std.HashSet Name)
    (pending : List Name) (visited : Std.HashSet Name) : MetaM (Std.HashSet Name) := do
  if required.toList.all visited.contains then return visited
  match pending with
  | [] => return visited
  | currentName :: remaining =>
    if visited.contains currentName || !possible.contains currentName then
      return ← valueClosure memo environment possible required remaining visited
    let visited := visited.insert currentName
    match environment.find? currentName with
    | none => valueClosure memo environment possible required remaining visited
    | some declaration => match declarationValue? declaration with
      | none => valueClosure memo environment possible required remaining visited
      | some value =>
        let constants ← try valueConstants memo possible value {} catch error =>
          throwError "source value traversal of {currentName}: {error.toMessageData}"
        valueClosure memo environment possible required (constants.toList ++ remaining) visited

private def checkedClosure (root : Syntax) (targets : Array Name) : CommandElabM (Name × Std.HashSet Name) := do
  let rootName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo root)
  let environment ← getEnv
  let some declaration := environment.find? rootName | throwErrorAt root "full-output endpoint declaration is unavailable"
  let some _ := declarationValue? declaration | throwErrorAt root "full-output endpoint has no declaration value"
  let graph := rawValueGraph environment [rootName] {} {}
  let possible := rawCandidates graph targets.toList
  let requested := targets.foldl (fun names dependencyName => names.insert dependencyName) ({} : Std.HashSet Name)
  let memo ← IO.mkRef ({} : FormalLivenessCache)
  let closure ← liftTermElabM (valueClosure memo environment possible requested [rootName] {})
  pure (rootName, closure)

elab "#guard_full_output_values " root:ident " includes " "[" required:ident,* "]" : command => do
  let requiredNames ← required.getElems.mapM fun requiredSyntax => liftCoreM (realizeGlobalConstNoOverloadWithInfo requiredSyntax)
  let (rootName, closure) ← checkedClosure root requiredNames
  for requiredSyntax in required.getElems do
    let requiredName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo requiredSyntax)
    unless closure.contains requiredName do
      throwErrorAt root "full-output endpoint {rootName} does not reach {requiredName} through declaration values"

elab "#guard_full_output_values " root:ident " excludes " "[" forbidden:ident,* "]" : command => do
  let forbiddenNames ← forbidden.getElems.mapM fun forbiddenSyntax => liftCoreM (realizeGlobalConstNoOverloadWithInfo forbiddenSyntax)
  let (rootName, closure) ← checkedClosure root forbiddenNames
  for forbiddenSyntax in forbidden.getElems do
    let forbiddenName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo forbiddenSyntax)
    if closure.contains forbiddenName then
      throwErrorAt root "legacy endpoint {rootName} unexpectedly reaches {forbiddenName} through declaration values"

namespace Controls
def computationalAnchor (value : Nat) : Nat := value + 1
def computationalUse (value : Nat) : Nat := computationalAnchor value
#guard_full_output_values computationalUse includes [computationalAnchor]
theorem anchor : True := True.intro
theorem actual : True := anchor
theorem usedLet : True := let receipt := anchor; receipt
theorem identity (receipt : True) : True := receipt
theorem actualApplication : True := identity anchor
theorem discard (_receipt : True) : True := True.intro
theorem ignoredApplication : True := discard anchor
theorem binderTypeOnly (_receipt : anchor = anchor) : True := True.intro
theorem unusedLet : True := let _receipt := anchor; True.intro
theorem betaOnly : True := (fun _ : True => True.intro) anchor
theorem typeArgument (_type : Prop) : True := True.intro
theorem typeArgumentOnly : True := typeArgument (anchor = anchor)
theorem typeBinderOnly (receipt : True) : True := typeArgument (receipt = receipt)
theorem nestedTypeArgumentOnly : True := typeBinderOnly anchor
theorem letTypeOnly : True := let _receipt : anchor = anchor := rfl; True.intro
theorem wrapper (receipt : True) : True := discard receipt
theorem wrappedIgnored : True := wrapper anchor
theorem forward (receipt : True) : True := identity receipt
theorem forwardedActual : True := forward anchor
#guard_full_output_values actual includes [anchor]
#guard_full_output_values usedLet includes [anchor]
#guard_full_output_values actualApplication includes [anchor]
#guard_full_output_values forwardedActual includes [anchor]

/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.ignoredApplication does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values ignoredApplication includes [anchor]

/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.binderTypeOnly does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values binderTypeOnly includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.unusedLet does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values unusedLet includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.betaOnly does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values betaOnly includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeArgumentOnly does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values typeArgumentOnly includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.nestedTypeArgumentOnly does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values nestedTypeArgumentOnly includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.letTypeOnly does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values letTypeOnly includes [anchor]
/-- error: full-output endpoint BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.wrappedIgnored does not reach BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor through declaration values -/
#guard_msgs in
#guard_full_output_values wrappedIgnored includes [anchor]
/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.anchor

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.actual' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.actual

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.usedLet' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.usedLet

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.identity

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.actualApplication' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.actualApplication

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.discard' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.discard

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.ignoredApplication' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.ignoredApplication

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.binderTypeOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.binderTypeOnly

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.unusedLet' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.unusedLet

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.betaOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.betaOnly

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeArgument' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeArgument

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeArgumentOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeArgumentOnly

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.letTypeOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.letTypeOnly

end Controls
end BeaconcryptCore.Computational.FullOutputValidationValueGuards

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeBinderOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.typeBinderOnly

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.nestedTypeArgumentOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.nestedTypeArgumentOnly

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.wrapper' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.wrapper

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.wrappedIgnored' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.wrappedIgnored

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.forward' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.forward

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.forwardedActual' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationValueGuards.Controls.forwardedActual


namespace BeaconcryptCore.Computational

#guard_full_output_values AdaptiveCtxFullOutputValidation.canonical_distance_le_indDollar_add_two_intctxt includes [
  AdaptiveCtxFullOutputValidation.validationReduction,
  CtxNonceAeadFullOutputValidation.validationInput,
  CtxNonceAeadFullOutputValidation.validationAccept,
  CtxNonceAeadFullOutputValidation.candidateCiphertext,
  CtxNonceAeadFullOutputValidation.candidatesAccept,
  CtxNonceAeadFullOutputValidation.randomValidationContinuation_le,
  CtxNonceAeadFullOutputValidation.sampleCiphertext_injective,
  CtxNonceAeadFullOutputValidation.validationSample_card,
  FullOutputValidationProbability.vector_le]

#guard_full_output_values AdaptiveCtxFullOutputSharedPreparation.prepared_reduction_bounds includes [
  AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound,
  AdaptiveCtxFullOutputValidation.validationReduction_seal_bound]

#guard_full_output_values AdaptiveCtxFullOutputSharedPreparation.prepared_experiment_bounds includes [
  AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound,
  AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound,
  AdaptiveCtxFullOutputQueryBounds.validationSeal_plaintext_32]

-- The unchanged legacy theorem cannot satisfy the new-construction dependency requirement.
#guard_full_output_values AdaptiveCtxPrefixValidation.canonical_distance_le_indDollar_add_two_intctxt excludes [
  AdaptiveCtxFullOutputValidation.validationReduction,
  CtxNonceAeadFullOutputValidation.randomValidationContinuation_le,
  AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound]

end BeaconcryptCore.Computational
