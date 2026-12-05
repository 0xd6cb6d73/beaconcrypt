-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin
/-! A structural joint execution preserves every further observation whose complete oracle trees agree. This strengthens the observation of an existing same-tree join without changing its program, oracle calls or sampled replies. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement
variable {I A B C D : Type} {spec : OracleSpec.{0,0} I}

/-- Equality of two maps of one literal free oracle tree identifies their observations at every supported leaf. -/
theorem map_supported (left right : A → D) (work : OracleComp spec A)
    (same : left <$> work = right <$> work) (value : A) (reached : value ∈ support work) :
    left value = right value := by
  induction work using OracleComp.inductionOn with
  | pure actual =>
    have selected : value = actual := OracleComp.eq_of_mem_support_pure _ reached
    subst value
    change PFunctor.FreeM.pure (left actual) = PFunctor.FreeM.pure (right actual) at same
    injection same
  | query_bind query next ih =>
    change PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) =
      PFunctor.FreeM.liftBind query (fun reply => right <$> next reply) at same
    injection same with queryEq continuationEq
    rw [mem_support_bind_iff] at reached
    obtain ⟨reply, _queried, continued⟩ := reached
    exact ih reply (congrFun continuationEq reply) continued

/-- Every further common literal-tree observation is equal on the existing structural join, regardless of which coarser observation originally defined it. -/
theorem refined (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second) (firstExtra : A → D) (secondExtra : B → D)
    (extra : firstExtra <$> first = secondExtra <$> second)
    (result : {pair : A × B // left pair.1 = right pair.2})
    (reached : result ∈ support
      (RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.program left right first second same)) :
    firstExtra result.val.1 = secondExtra result.val.2 := by
  apply map_supported (fun value => firstExtra value.val.1) (fun value => secondExtra value.val.2) _ _ result reached
  have original := congrArg (Functor.map firstExtra)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.first_map left right first second same)
  have other := congrArg (Functor.map secondExtra)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.second_map left right first second same)
  simp only [Functor.map_map] at original other
  exact original.trans (extra.trans other.symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement.map_supported' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement.map_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement.refined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement.refined
