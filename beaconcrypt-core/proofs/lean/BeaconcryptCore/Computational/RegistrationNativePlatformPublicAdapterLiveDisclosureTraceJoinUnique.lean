-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement
/-! Two exact free-tree marginals determine the structural pairing. Extra private annotations can therefore be added and erased while retaining the same original joint execution, rather than selecting a new probability coupling. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique
variable {I A B C : Type} {spec : OracleSpec.{0,0} I}

/-- Jointly injective literal-tree observations identify the complete original oracle tree. -/
theorem maps_ext (left : A → B) (right : A → C)
    (faithful : ∀ first second, left first = left second → right first = right second → first = second)
    (first second : OracleComp spec A) (one : left <$> first = left <$> second)
    (two : right <$> first = right <$> second) : first = second := by
  induction first using OracleComp.inductionOn generalizing second with
  | pure actual =>
    cases second with
    | pure other =>
      change PFunctor.FreeM.pure (left actual) = PFunctor.FreeM.pure (left other) at one
      change PFunctor.FreeM.pure (right actual) = PFunctor.FreeM.pure (right other) at two
      injection one with firstEq
      injection two with secondEq
      exact congrArg pure (faithful actual other firstEq secondEq)
    | queryBind query next =>
      change PFunctor.FreeM.pure (left actual) = PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) at one
      cases one
  | query_bind query next ih =>
    cases second with
    | pure other =>
      change PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) = PFunctor.FreeM.pure (left other) at one
      cases one
    | queryBind selected following =>
      change PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) =
        PFunctor.FreeM.liftBind selected (fun reply => left <$> following reply) at one
      injection one with queryEq continuationEq
      cases queryEq
      change PFunctor.FreeM.liftBind query (fun reply => right <$> next reply) =
        PFunctor.FreeM.liftBind query (fun reply => right <$> following reply) at two
      injection two with _ otherContinuation
      change OracleComp.queryBind query next = OracleComp.queryBind query following
      apply congrArg (fun continuation : spec.Range query → OracleComp spec A => OracleComp.queryBind query continuation)
      funext reply
      exact ih reply (following reply) (congrFun (eq_of_heq continuationEq) reply)
        (congrFun otherContinuation reply)

/-- Extra private annotation erasure with both original literal-tree marginals gives the identical earlier structural pairing. -/
theorem pairing (left : A → C) (right : B → C)
    (first second : OracleComp spec {pair : A × B // left pair.1 = right pair.2})
    (one : (fun value => value.val.1) <$> first = (fun value => value.val.1) <$> second)
    (two : (fun value => value.val.2) <$> first = (fun value => value.val.2) <$> second) : first = second :=
  maps_ext (fun value => value.val.1) (fun value => value.val.2)
    (fun _ _ sameFirst sameSecond => Subtype.ext (Prod.ext sameFirst sameSecond)) first second one two

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique.maps_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique.maps_ext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique.pairing' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique.pairing
