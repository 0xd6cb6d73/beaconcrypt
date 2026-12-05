-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordOrdinary
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual established record callbacks retain complete source replies, failed frame reservations and the same persistent platform through free Word realization. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords
open RegistrationNativePlatformSecretWordOrdinary (State evaluate platform record)
open RegistrationNativeSecretWordInterface (Spec)
open PqxdhRecordLiftInterface (RecordQuery)
variable {n : Nat} {KemSK Platform E A : Type} {source : RegistrationNativeMldsa.Source}
private theorem platform_realized (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : StateT Platform ProbComp A) (previous : Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate ∘ₛ
      RegistrationNativePlatformPublicCoinEmbedding.embed)
      ((RegistrationNativePlatformPublicFrontend.platformFull work).run previous) = (platform work).run previous := by
  simp only [RegistrationNativePlatformPublicFrontend.platformFull, platform, StateT.run,
    ← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler (work.run previous))
  funext coin
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicFrontend.publicCoin,
    simulateQ_spec_query, RegistrationNativePlatformPublicCoinEmbedding.embed]
  rfl

private theorem gate_realized (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (reserve : Nat → StateT Platform ProbComp (core.result.Result Unit E))
    (size : A → Nat) (output : Option A) (previous : Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate ∘ₛ
      RegistrationNativePlatformPublicCoinEmbedding.embed)
      ((RegistrationNativePlatformOrdinaryGate.gate (fun amount => RegistrationNativePlatformPublicFrontend.platformFull (reserve amount)) size output).run previous) =
      (RegistrationNativePlatformOrdinaryGate.gate (fun amount => platform (reserve amount)) size output).run previous := by
  cases output with
  | none => rfl
  | some value =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, simulateQ_bind]
      rw [platform_realized]
      congr 1
      funext result
      cases result.1 <;> rfl

private theorem record_query_realized (candidate : PqxdhKemIndCca.MlKemSharedSecret) (query : RecordQuery) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate ∘ₛ
      RegistrationNativePlatformPublicCoinEmbedding.embed)
      (RegistrationNativePlatformPublicFrontend.old (.inr query)) = (Spec n KemSK).query (.inr query) := by
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicFrontend.old, simulateQ_spec_query,
    RegistrationNativePlatformPublicCoinEmbedding.embed]
  rfl

/-- Every actual record callback keeps its original advanced or failed reply, frame reservation and complete common platform poststate. -/
theorem record_source (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (reserve : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (query : RecordQuery)
    (before : State source Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate ∘ₛ
      RegistrationNativePlatformPublicCoinEmbedding.embed)
      ((RegistrationNativePlatformPublicFrontend.record reserve query).run (evaluate candidate before)) =
    Prod.map id (evaluate candidate) <$> (record reserve query).run before := by
  rcases query with (send | raw) | ⟨index, plaintext | raw⟩
  · simp only [RegistrationNativePlatformPublicFrontend.record, record, StateT.run, evaluate,
      Prod.map_def, id_eq, simulateQ_bind, record_query_realized, map_bind]
    refine bind_congr (fun output => ?_)
    have same := gate_realized (n := n) (KemSK := KemSK) candidate reserve
      (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) output before.2
    simp only [StateT.run] at same
    rw [same]
    simp only [simulateQ_pure, map_pure]
  · simp only [RegistrationNativePlatformPublicFrontend.record, record, StateT.run, evaluate,
      Prod.map_def, id_eq, simulateQ_map]
    rw [record_query_realized (n := n) (KemSK := KemSK) candidate (.inl (.inr raw))]
    simp only [Functor.map_map]
  · simp only [RegistrationNativePlatformPublicFrontend.record, record, StateT.run, evaluate,
      Prod.map_def, id_eq, RegistrationNativeSecretWordMessage.State.eval]
    cases found : before.1.beacons[index]? with
    | none => rfl
    | some owner =>
      simp only [simulateQ_bind, record_query_realized, map_bind]
      refine bind_congr (fun output => ?_)
      have same := gate_realized (n := n) (KemSK := KemSK) candidate reserve
        (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) output before.2
      simp only [StateT.run] at same
      rw [same]
      simp only [simulateQ_pure, map_pure]
  · simp only [RegistrationNativePlatformPublicFrontend.record, record, StateT.run, evaluate,
      Prod.map_def, id_eq, RegistrationNativeSecretWordMessage.State.eval]
    cases found : before.1.beacons[index]? with
    | none => rfl
    | some owner =>
      simp only [simulateQ_map]
      rw [record_query_realized (n := n) (KemSK := KemSK) candidate
        (.inr (owner.view.worldOwner, .inr raw))]
      simp only [Functor.map_map]
#guard_full_output_values record_source includes [gate_realized, record_query_realized]
#guard_full_output_values record_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source
