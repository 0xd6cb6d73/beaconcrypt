-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
/-! The actual nested Beacon source primitive program factors into the minimal indexed-KEM/root interface. Classical requests execute the original owner's actual sampler; owner/environment state, opaque handle and exact root request are preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor
open PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {I KemSK E Auxiliary : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem lift_apply {T X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) : (StateT.lift work : StateT T m X) before = (fun reply => (reply, before)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

abbrev M := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

noncomputable def other (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) : QueryImpl RegistrationNativeKemInterface.OtherSpec
      (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) := fun query =>
  RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.sample
    (Prod.fst <$> (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
      ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩))

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK)
      (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary))
  | .inl (.inl query) => other setup owner oneTime query
  | .inl (.inr query) => StateT.lift (StateT.lift ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr query))))
  | .inr request => StateT.lift (StateT.lift ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request))))

private theorem decapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ciphertext : core.option.Option (Array Std.U8 1088#usize)) :
    simulateQ (actual (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon (some owner.kemHandle) (.decapsulate ciphertext)) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore setup owner oneTime (.decapsulate ciphertext) := by
  funext owners environment
  cases ciphertext with
  | none => rfl
  | some ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old,
        RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore,
        RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
        RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
        RegistrationNativeBeaconFrontend.agreementCore, RegistrationNativeBeaconFrontend.primitive, RegistrationNativeBeaconFrontend.kem,
        RegistrationNativeKemInterface.beacon, simulateQ_map, simulateQ_spec_query,
        RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        actual, StateT.run, map_apply, lift_apply, Functor.map_map, Prod.map_def, id_eq]
      rfl

/-- The complete actual Beacon primitive callback is exactly the minimal indexed-KEM/root program with its original owner-specific sampler and unchanged nested state. -/
theorem agreementCore (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    simulateQ (actual (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon (some owner.kemHandle) query) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore setup owner oneTime query := by
  cases query with
  | root request => rfl
  | decapsulate ciphertext => exact decapsulate setup owner oneTime ciphertext
  | encapsulate key => rfl
  | convertPublic key | convertSecret role | generate role | dh request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, actual, other,
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore,
      RegistrationNativeBeaconFrontend.agreementCore, RegistrationNativeBeaconFrontend.primitive,
      RegistrationNativeKemInterface.beacon, RegistrationNativeKemInterface.other, simulateQ_spec_query]
    rfl

/-- The owner-specific source factor retains every adaptive controller continuation and full nested state, rather than only the returned root. -/
theorem agreementCore_program {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    simulateQ (actual (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon (some owner.kemHandle)) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore setup owner oneTime) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, agreementCore, ih]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore_program
