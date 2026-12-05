-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowSendView
/-! Per-low-query commutation of the route-A' World client: the Codex side of the common view-level step.

The common view-level step is defined from the Codex side by reading a view back as a Codex state. This module shows that every Codex low query and every Codex native query is the projection of the common step (`codex_view_low`, `codex_view`), from every Codex state and with no premise: the archival entry family is input-congruent for the analysis projection at every low query in both Accept-exposure modes (`family_input`: the non-record callbacks by `LaterDisclosureWorldNeutralBeacon.family_step`, the record callbacks by their root-free bodies), the captured fields are blind to the projection, and a disclosed archive read back as a list discloses, with the startup fields, what the original archive discloses. Together with the World-client equations of the other modules this gives, through VCVio's state-projection rule, equal projected executions of any first phase from related start states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env EnvM Placed OwnersAligned withWorld worldOf zoom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskJ maskE maskW JointA jointA
  jointRunA codexRun jointRun joint Step Input)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

section Codex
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

local notation "worldOf'" => worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route

/-- The archival entry family is input-congruent for the analysis projection at every low query, in both Accept-exposure modes. -/
theorem family_input (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper exposed query) := by
  by_cases record : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.RecordLow query
  · rcases query with (coin | command) | refused
    · exact False.elim record
    · cases command with
      | serverSend keyId plaintext =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (gatedCodex reserveFrame (worldOf' (.inr (.inr (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId)))))))
            (fun e => record_server_run setup wire route reserveFrame keyId _ e)
            (gated_input reserveFrame _ (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
              (.inr (.inr (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId))))) w))
      | serverRaw raw =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (rawCodex (worldOf' (.inr (.inr (.inl (.inr (TranscriptAuthParts.absSlice raw)))))))
            (fun e => record_serverRaw_run setup wire route reserveFrame _ e)
            (raw_input _ (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
              (.inr (.inr (.inl (.inr (TranscriptAuthParts.absSlice raw))))) w))
      | beaconSend owner plaintext =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (beaconBody setup wire route reserveFrame owner (TranscriptAuthParts.absSlice plaintext))
            (fun e => record_beacon_run setup wire route reserveFrame owner _ e)
            (beaconBody_input setup wire route reserveFrame owner _)
      | beaconRaw owner raw =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (beaconRawBody setup wire route owner (TranscriptAuthParts.absSlice raw))
            (fun e => record_beaconRaw_run setup wire route reserveFrame owner _ e)
            (beaconRawBody_input setup wire route owner _)
      | _ => exact False.elim record
    · cases refused with
      | serverSend keyId bytes oversized =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (gatedCodex reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId)))))))
            (fun e => record_server_run setup wire route reserveFrame keyId bytes e)
            (gated_input reserveFrame _ (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
              (.inr (.inr (.inl (.inl (bytes, keyId))))) w))
      | beaconSend owner bytes oversized =>
          exact codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper selected prepared wire route reserveFrame exposed _ trivial
            (beaconBody setup wire route reserveFrame owner bytes)
            (fun e => record_beacon_run setup wire route reserveFrame owner bytes e)
            (beaconBody_input setup wire route reserveFrame owner bytes)
  · exact (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step (n := n) setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper exposed query record).input

/-- Every Codex low query is the projection of the common view-level step, from every Codex state. -/
theorem codex_view_low (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (c : CodexState n mlSource KemSK P) :
    Prod.map id (viewC created start) <$>
        (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept query).run c =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start query).run (viewC created start c) := by
  obtain ⟨x, past⟩ := c
  rw [implLow_run, codexLow_run]
  have input := family_input setup checks representation created writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selected prepared wire route reserveFrame (decide (x.1.parsedAccepts = selectedAccept)) query x
  let post : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (State n mlSource KemSK P × EntryCache) →
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × View n mlSource KemSK P := fun r =>
    (r.1, (r.2, disclose (past ++ fields created (native zeroRoots x.1) ++ current created r.2.1) ∪ baseOf created start))
  calc _ = post <$> (Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n)
          setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer
          credential keyView failure allocation reserveRegistration reservePeer erased helper
          (decide (x.1.parsedAccepts = selectedAccept)) query)).run x) := by
        simp only [Functor.map_map]
        rfl
    _ = post <$> (Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n)
          setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer
          credential keyView failure allocation reserveRegistration reservePeer erased helper
          (decide (x.1.parsedAccepts = selectedAccept)) query)).run (maskJ x)) := by
        rw [input]
    _ = _ := by
        simp only [Functor.map_map]
        congr 1
        funext r
        show (r.1, (maskJ r.2, disclose (past ++ fields created (native zeroRoots x.1) ++ current created r.2.1) ∪ baseOf created start)) =
          (r.1, (maskJ r.2, disclose ((disclose past ∪ baseOf created start).toList ++ fields created (native zeroRoots x.1) ++
            current created r.2.1) ∪ baseOf created start))
        rw [disclose_reread]

/-- Every Codex native query is the projection of the common native step, from every Codex state (memo section 7, the Codex side of every per-query commutation). -/
theorem codex_view (query : RegistrationNativeInterface.Spec.Domain) (c : CodexState n mlSource KemSK P) :
    Prod.map id (viewC created start) <$>
        (codexNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
          allocation reserveRegistration reservePeer erased helper selectedAccept query).run c =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start query).run (viewC created start c) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (viewC created start)
    (codex_view_low setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query) c

/-- Every Codex first-phase program is the projection of the common view-level execution, from every Codex state. -/
theorem codex_program {α : Type} (work : OracleComp RegistrationNativeInterface.Spec α) (c : CodexState n mlSource KemSK P) :
    Prod.map id (viewC created start) <$>
        (simulateQ (codexNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
          failure allocation reserveRegistration reservePeer erased helper selectedAccept) work).run c =
      (simulateQ (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept start) work).run (viewC created start c) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (viewC created start)
    (codex_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame) work c

end Codex

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_view_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_view_low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_program
