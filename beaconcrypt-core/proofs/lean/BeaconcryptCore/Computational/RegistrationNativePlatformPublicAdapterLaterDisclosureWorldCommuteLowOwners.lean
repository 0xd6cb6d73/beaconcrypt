-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFinish

/-! The six actual environment callbacks preserve the Beacon-to-World owner alignment. Together with the existing placement/archive/coverage preservation and bypass cases, this closes the joint invariant and the invariant-gated whole-program projection of the route-A' known World client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World JointA jointRun jointRunA)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι α : Type} {base : OracleSpec ι}

section Callbacks
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

/-- Every actual environment callback, in either KEM exposure mode, preserves exact Beacon-to-World owner alignment. -/
theorem aligned_low (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (e : State n mlSource KemSK P) (w : World n) (aligned : OwnersAligned e w) :
    ∀ result ∈ support ((jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) exposed query)).run (e, w)),
      OwnersAligned result.2.1 result.2.2 := by
  rcases query with (coin | command) | result
  · exact False.elim environment
  · cases command with
    | create edPin mlPin keyId =>
      exact create_quiet_aligned setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge
        writer edPin mlPin keyId e w aligned
    | bundle index =>
      exact frame_aligned _ (bundle_quiet_keeps setup checks representation created selected prepared.pairs prepared.publicKey
        prepared.challenge writer index) e w aligned
    | hmac key message =>
      exact frame_aligned _ (hmac_quiet_keeps setup checks representation created selected prepared.pairs prepared.publicKey
        prepared.challenge writer key message) e w aligned
    | accept raw =>
      unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      cases packet : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        simp only [packet]
        exact frame_aligned _ (keeps_pure ownerIndices none) e w aligned
      | some init =>
        simp only [packet]
        exact frame_aligned _ (keeps_map ownerIndices _ _ (accept_indices setup checks representation created.seed selected
          prepared.pairs prepared.publicKey prepared.challenge exposed reserveRegistration init)) e w aligned
    | build session payload =>
      exact frame_aligned _ (keeps_map ownerIndices _ _ (build_indices setup credential keyView failure allocation erased
        reservePeer helper writer (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false)
        setup.hmac session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) e w aligned
    | finish index raw =>
      exact frame_aligned _ (keeps_map ownerIndices _ _ (finish_indices
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup selected prepared.pairs
        prepared.publicKey prepared.challenge exposed _ index _)) e w aligned
    | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => exact False.elim environment
  · exact False.elim environment

end Callbacks

section Native
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The archival annotation preserves owner alignment around each actual environment callback. -/
theorem annotated_aligned (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (s : JointA n mlSource KemSK P) (prior : OwnersAligned s.1.entry s.2) :
    ∀ result ∈ support ((jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation
      writer credential keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared query)).run s),
      OwnersAligned result.2.1.entry result.2.2 := by
  obtain ⟨a, w⟩ := s
  intro result reached
  rw [jointAnnotated_run, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  exact aligned_low setup checks representation a.created writer credential keyView failure allocation reserveRegistration reservePeer
    erased helper selected prepared (decide (a.entry.parsedAccepts = selectedAccept)) query environment a.entry w prior inner called

/-- Every native environment command preserves owner alignment through all of its annotated low queries. -/
theorem aligned_env (command : RegistrationNativeEntropyInterface.EnvQuery) (s : JointA n mlSource KemSK P)
    (prior : OwnersAligned s.1.entry s.2) :
    ∀ result ∈ support ((jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared wire route reserveFrame (.inr command.val)).run s),
      OwnersAligned result.2.1.entry result.2.2 := by
  rw [jointLow_env]
  exact preserves_allowed _ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow
    (fun s => OwnersAligned s.1.entry s.2)
    (fun query s environment before => annotated_aligned setup checks representation writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query environment s before)
    _ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free command) s prior

/-- Every actual native query preserves the full joint invariant, without adding a source execution or cryptographic premise. -/
theorem inv_preserved (query : RegistrationNativeInterface.Spec.Domain) (s : JointA n mlSource KemSK P)
    (prior : Inv created start s) :
    ∀ result ∈ support ((jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared wire route reserveFrame query).run s), Inv created start result.2 := by
  by_cases environment : ∃ command : RegistrationNativeEntropyInterface.EnvQuery, query = .inr command.val
  · obtain ⟨command, rfl⟩ := environment
    intro result reached
    have priorParts := (inv_iff created start s).mp prior
    exact (inv_iff created start result.2).mpr
      ⟨env_base setup checks representation created start writer credential keyView failure allocation reserveRegistration reservePeer
        erased helper selectedAccept selected prepared wire route reserveFrame command s priorParts.1 result reached,
       aligned_env setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
        selectedAccept selected prepared wire route reserveFrame command s priorParts.2 result reached⟩
  · apply bypass_inv setup checks representation created start writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared wire route reserveFrame query _ s prior
    intro command same isEnvironment
    exact environment ⟨⟨command, isEnvironment⟩, same⟩

/-- Every scoped native program of the known World client projects to the common view-level execution from any state satisfying the joint invariant. -/
theorem joint_program (work : OracleComp RegistrationNativeInterface.Spec α)
    (scope : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLedgerScope.Allowed)
    (s : JointA n mlSource KemSK P) (prior : Inv created start s) :
    Prod.map id (viewJ created start) <$>
      (simulateQ (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
        selectedAccept selected prepared wire route reserveFrame) work).run s =
    (simulateQ (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept start) work).run (viewJ created start s) := by
  exact map_run_allowed _ _ RegistrationNativePlatformPublicAdapterLedgerScope.Allowed (Inv created start) (viewJ created start)
    (fun query s _ inv => inv_preserved setup checks representation created start writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame query s inv)
    (fun query s allowed inv => low_commute setup checks representation created start writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame query allowed s inv)
    work scope s prior

end Native

#guard_full_output_values aligned_low includes [create_quiet_aligned, bundle_quiet_keeps, accept_indices, build_indices, finish_indices, hmac_quiet_keeps]
#guard_full_output_values aligned_env includes [preserves_allowed, annotated_aligned, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free]
#guard_full_output_values inv_preserved includes [env_base, aligned_env, bypass_inv]
#guard_full_output_values joint_program includes [map_run_allowed, inv_preserved, low_commute]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.inv_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.inv_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.joint_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.joint_program
