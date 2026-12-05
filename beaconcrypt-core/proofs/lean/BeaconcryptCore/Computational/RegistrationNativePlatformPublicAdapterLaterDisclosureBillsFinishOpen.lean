-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
/-! One optional actual opening capability in the output-fed source Beacon continuation. Its inner commitment hash remains a separate source primitive count. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- The actual sequence-one output-fed source program asks for at most one optional opening capability; invalid frames and missing opening material retain their original refusal. -/
theorem seed_open_bound (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    (RegistrationBeaconSeed.program source descriptor output).IsQueryBoundP
      (fun query => query.isRight = true) 1 := by
  unfold RegistrationBeaconSeed.program
  split
  · simp only [isQueryBoundP_map_iff, PqxdhServerAuthBeaconFactor.primLabels,
      QueryImpl.apply_compose, simulateQ_ofLift_eq_self, RawCtxWholeOwner.adapter]
    split
    · trivial
    · simp only [isQueryBoundP_query_bind_iff, Sum.isRight, not_true_eq_false,
        false_or, ite_true, Nat.sub_self]
      exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  · trivial

variable {n : Nat}

private theorem opening_inner_hash (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RawCtxSourceOpen.OpenSpec.Domain) :
    ((RegistrationBeaconRecordSourceProgram.read (n := n) source writer ∘ₛ RegistrationRawReceiveBridge.modelAdapter)
      (.inr query)).IsQueryBoundP Hash (if query.isLeft then 1 else 0) := by
  cases query with
  | inl bytes =>
    change ((fun digest => (RegistrationRawSealBridge.toOption
      (.Some (RegistrationAuthenticationShared.digestArray digest))).map PqxdhRefinement.absBytes) <$>
        (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query (.inr (.hash bytes))) :
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n CtxRomAuth.CtxDigest)).IsQueryBoundP Hash 1
    simp [Hash]
  | inr input =>
    change (pure _ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n _).IsQueryBoundP Hash 0
    trivial

/-- Expanding one actual optional opening capability counts its original CTX commitment hash and retains every parse, AD and AEAD rejection. -/
theorem source_open_hash (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (input : RawCtxWholeOwner.OpenInput) :
    (RegistrationBeaconRecordSourceProgram.primitive (n := n) source writer (.inr input)).IsQueryBoundP Hash 1 := by
  unfold RegistrationBeaconRecordSourceProgram.primitive
  simp only [QueryImpl.apply_compose, RawCtxSourceOpen.nativeAdapter, ← QueryImpl.simulateQ_compose]
  apply (RawCtxSourceOpen.openInput_bounds input).1.simulateQ_of_step
  · intro query counted
    cases query with
    | inl bytes =>
      simpa only [QueryImpl.apply_compose, RawCtxSourceOpen.openLift, simulateQ_spec_query,
        Sum.isLeft, ite_true] using opening_inner_hash (n := n) source writer (.inl bytes)
    | inr input => cases counted
  · intro query uncounted
    cases query with
    | inl bytes => exact False.elim (uncounted rfl)
    | inr input =>
      simpa only [QueryImpl.apply_compose, RawCtxSourceOpen.openLift, simulateQ_spec_query,
        Sum.isLeft, Bool.false_eq_true, ite_false] using opening_inner_hash (n := n) source writer (.inr input)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.seed_open_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.seed_open_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.source_open_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.source_open_hash
