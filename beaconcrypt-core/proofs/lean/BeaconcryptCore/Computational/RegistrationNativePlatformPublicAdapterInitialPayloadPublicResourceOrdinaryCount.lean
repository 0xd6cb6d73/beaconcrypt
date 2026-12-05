-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicFrontendCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicNativeCaps
/-! Literal ongoing source record callbacks have their own one-request allowance. All corrected registration, coin, HMAC and hash callbacks use the record-free local source language. The count includes rejected, absent-owner and fallible reservation paths and is independent of initialization attempts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicFrontend
open RegistrationNativePlatformPublicFrontendCaps (IsRecord)
open PqxdhRecordLiftInterface (RecordQuery)
variable {n : Nat} {P E A KemSK : Type}

private theorem platform_zero (work : StateT P ProbComp A) (before : P) :
    ((platformFull (n := n) (KemSK := KemSK) work).run before).IsQueryBoundP IsRecord 0 := by
  unfold platformFull StateT.run
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ (work.run before) 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [RegistrationNativePlatformPublicFrontend.publicCoin, isQueryBoundP_query_iff, IsRecord, false_implies]

private theorem old_bound (query : RecordQuery) :
    (old (n := n) (KemSK := KemSK) (.inr query)).IsQueryBoundP IsRecord 1 := by
  simp [old, isQueryBoundP_query_iff, IsRecord]

private theorem gate_zero {B : Type} (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (size : B → Nat) (output : Option B) (before : P) :
    ((RegistrationNativePlatformOrdinaryGate.gate (fun amount => platformFull (n := n) (KemSK := KemSK) (reserve amount)) size output).run before).IsQueryBoundP IsRecord 0 := by
  cases output with
  | none => trivial
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind]
    apply (isQueryBoundP_bind (platform_zero _ before) (m := 0) ?_).mono (by omega)
    intro result _
    cases result.1 <;> trivial

/-- One actual ongoing source record executes at most one World record query, preserving original reservations and missing-owner behavior. -/
theorem record {source : RegistrationNativeMldsa.Source}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : RecordQuery) (before : State source P) :
    ((RegistrationNativePlatformPublicFrontend.record (n := n) (KemSK := KemSK) reserve query).run before).IsQueryBoundP IsRecord 1 := by
  rcases query with (send | raw) | ⟨index, (plaintext | raw)⟩
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run]
    apply (isQueryBoundP_bind (old_bound (.inl (.inl send))) (m := 0) ?_).mono (by omega)
    intro output _
    simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using gate_zero reserve _ output before.2
  · simpa only [RegistrationNativePlatformPublicFrontend.record, StateT.run, isQueryBoundP_map_iff] using
      old_bound (n := n) (KemSK := KemSK) (.inl (.inr raw))
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run]
    cases before.1.beacons[index]? with
    | none => trivial
    | some owner =>
      dsimp only
      apply (isQueryBoundP_bind (old_bound (.inr (owner.view.worldOwner, .inl plaintext))) (m := 0) ?_).mono (by omega)
      intro output _
      simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using gate_zero reserve _ output before.2
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run]
    cases before.1.beacons[index]? with
    | none => trivial
    | some owner =>
      simpa only [isQueryBoundP_map_iff] using old_bound (n := n) (KemSK := KemSK) (.inr (owner.view.worldOwner, .inr raw))

def Ordinary : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.serverSend _ _) | .inr (.serverRaw _) | .inr (.beaconSend _ _) | .inr (.beaconRaw _ _) => True
  | _ => False

instance : DecidablePred Ordinary := fun query => by
  cases query with
  | inl coin => simp only [Ordinary]; infer_instance
  | inr command => cases command <;> simp only [Ordinary] <;> infer_instance

private theorem execute_zero {source : RegistrationNativeMldsa.Source}
    (work : LocalM n KemSK P source A) (before : State source P) :
    ((executeLocal (KemSK := KemSK) work).run before).IsQueryBoundP IsRecord 0 :=
  RegistrationNativePlatformPublicFrontendCaps.local_zero (KemSK := KemSK) (work.run before)

variable {ι : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]

-- Keep the actual OPEN accept controller opaque while instantiating its zero-record bill, as in the native caps proof.
attribute [local irreducible] RegistrationNativePlatformServerOpenControl.accept

/-- Every actual source typed callback has its separate ongoing-record allowance, derived from the literal source controller. -/
theorem handler (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State source P) :
    ((RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query).run before).IsQueryBoundP IsRecord (if Ordinary query then 1 else 0) := by
  cases query with
  | inl coin => exact execute_zero _ before
  | inr command => cases command with
    | serverSend keyId plaintext => exact record reserveFrame (.inl (.inl (plaintext, keyId))) before
    | serverRaw raw => exact record reserveFrame (.inl (.inr raw)) before
    | beaconSend index plaintext => exact record reserveFrame (.inr (index, .inl plaintext)) before
    | beaconRaw index raw => exact record reserveFrame (.inr (index, .inr raw)) before
    | hmac key bytes => trivial
    | create _ _ _ | bundle _ | accept _ | build _ _ | finish _ _ | hash _ => exact execute_zero _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount.handler
