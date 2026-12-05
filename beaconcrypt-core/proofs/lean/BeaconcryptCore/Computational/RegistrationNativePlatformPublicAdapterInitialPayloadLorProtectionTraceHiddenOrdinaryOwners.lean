-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordOrdinary
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual creation and stateful Init publication use their source-derived no-shared-secret footprint to retain every native callback and common platform poststate under free Word realization. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformSecretWordOrdinary (State evaluate beacon)
open RegistrationNativeSecretWordMessage (zero)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I}
private theorem local_embedding (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate ∘ₛ
      (RegistrationNativePlatformPublicCoinEmbedding.embed ∘ₛ RegistrationNativePlatformPublicFrontend.embedLocal) =
      RegistrationNativePlatformSecretWordOwnerRealization.base candidate := by
  funext query
  cases query <;> simp only [QueryImpl.compose, RegistrationNativePlatformPublicFrontend.embedLocal,
    RegistrationNativePlatformPublicCoinEmbedding.embed, simulateQ_spec_query,
    RegistrationNativePlatformSecretWordOwnerRealization.base, RegistrationNativePlatformPublicFrontend.publicCoin]
  rfl

/-- Actual dynamic Init publication preserves writer failures, the whole owner/environment and persistent platform under literal Word realization. -/
theorem bundle (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (implementation : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (index : Nat) (before : State source Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate)
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.beacon
          (RegistrationNativePlatformPublicOwners.bundle RegistrationNativePlatformPublicFrontend.trusted
            (RegistrationNativePlatformPublicFrontend.writer implementation) setup source selected publicPrekey index))).run (evaluate candidate before))) =
    Prod.map id (evaluate candidate) <$>
      ((beacon (RegistrationNativePlatformPublicOwners.bundle RegistrationNativePlatformPublicFrontend.trusted
        (RegistrationNativePlatformPublicFrontend.writer implementation) setup source selected publicPrekey index)).run before) := by
  have independent := RegistrationNativePlatformSecretWordOwnerRealization.bundle (n := n)
    setup selected publicPrekey candidate implementation index before.1.beacons before.1.environment before.2
  simp only [StateT.run] at independent
  simp only [RegistrationNativePlatformPublicFrontend.executeLocal, RegistrationNativePlatformPublicFrontend.beacon,
    beacon, evaluate, Prod.map_def, id_eq, RegistrationNativeSecretWordMessage.State.eval, StateT.run,
    simulateQ_map, ← QueryImpl.simulateQ_compose, local_embedding]
  rw [independent]
  simp only [Functor.map_map]
/-- Actual creation retains the original key handle, owner/environment and full shared platform under literal Word realization. -/
theorem create (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (before : State source Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate)
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.beacon
          (RegistrationNativePlatformPublicOwners.create RegistrationNativePlatformPublicFrontend.trusted setup source selected publicPrekey edPin mlPin keyId))).run (evaluate candidate before))) =
    Prod.map id (evaluate candidate) <$>
      ((beacon (RegistrationNativePlatformPublicOwners.create RegistrationNativePlatformPublicFrontend.trusted setup source selected publicPrekey edPin mlPin keyId)).run before) := by
  have independent := RegistrationNativePlatformSecretWordOwnerRealization.create (n := n)
    setup selected publicPrekey candidate edPin mlPin keyId before.1.beacons before.1.environment before.2
  simp only [StateT.run] at independent
  simp only [RegistrationNativePlatformPublicFrontend.executeLocal, RegistrationNativePlatformPublicFrontend.beacon,
    beacon, evaluate, Prod.map_def, id_eq, RegistrationNativeSecretWordMessage.State.eval, StateT.run,
    simulateQ_map, ← QueryImpl.simulateQ_compose, local_embedding]
  rw [independent]
  simp only [Functor.map_map]
#guard_full_output_values bundle includes [RegistrationNativePlatformSecretWordOwnerRealization.bundle, local_embedding]
#guard_full_output_values create includes [RegistrationNativePlatformSecretWordOwnerRealization.create, local_embedding]
#guard_full_output_values bundle excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values create excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.create
