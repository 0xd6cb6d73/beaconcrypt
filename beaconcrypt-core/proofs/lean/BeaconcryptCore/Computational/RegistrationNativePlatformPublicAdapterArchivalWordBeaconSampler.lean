-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation
/-! Exact Beacon sampling keeps both owner/environment coordinates while issuing the original actual Native World coin requests. This is an equality of source programs, separate from a claim that the resulting World counters or backend effects vanish. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler
variable {n : Nat} {KemSK E Auxiliary Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev M := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def coin : QueryImpl unifSpec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.inl (.world (.inl query)))))

private theorem lift_apply {T X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) : (StateT.lift work : StateT T m X) before = (fun reply => (reply, before)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem coin_leaf (query : unifSpec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.effect (.inl query) : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary _) =
      (StateT.lift (StateT.lift (coin query)) : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) _) := by
  funext owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld, RegistrationNativeBeaconFrontend.effect,
    RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, coin, StateT.run, lift_apply, map_apply,
    simulateQ_map, simulateQ_spec_query, Functor.map_map, Prod.map_def, id_eq]
  rfl

def lift (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := StateT.lift (StateT.lift work)

private theorem lift_bind {Next : Type}
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (next : Value → OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Next) :
    lift (Auxiliary := Auxiliary) (work >>= next) = (lift work >>= fun value => lift (next value)) := by
  funext owners environment
  simp only [lift, StateT.monad_bind_def, StateT.bind, lift_apply, map_apply, bind_map_left, map_bind, Functor.map_map, Prod.map_def, id_eq]

/-- The actual source Beacon sampler is exactly the same Native World coin program lifted through the unchanged owner/environment coordinates. Its actual coin effects remain in the source program. -/
theorem sample (work : ProbComp Value) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.sample work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) =
      lift (Auxiliary := Auxiliary) (simulateQ (coin (n := n) (source := source) (E := E) (KemSK := KemSK)) work) := by
  unfold RegistrationNativeBeaconFrontend.sample
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_program]
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih, lift_bind]
    have same := coin_leaf (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) query
    rw [same]
    rfl

/-- Running the actual nested sampler preserves both literal source state coordinates and the full Native World coin program. -/
theorem sample_run (work : ProbComp Value) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.sample work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)).run owners).run environment =
      (fun reply => ((reply, owners), environment)) <$> simulateQ (coin (n := n) (source := source) (E := E) (KemSK := KemSK)) work := by
  rw [sample]
  simp only [lift, StateT.run, lift_apply, map_apply, Functor.map_map, Prod.map_def, id_eq]

/-- Any actual stateful source interpreter, including the persistent root Book and occurrence collector, retains every real coin side effect and backend poststate while the sampler leaves owners/environment unchanged. -/
theorem sample_interpreted {S : Type}
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : ProbComp Value) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (before : S) :
    (simulateQ implementation (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.sample work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)).run owners).run environment)).run before =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (simulateQ (implementation ∘ₛ coin) work).run before := by
  rw [sample_run, simulateQ_map, StateT.run_map, QueryImpl.simulateQ_compose]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample_interpreted
