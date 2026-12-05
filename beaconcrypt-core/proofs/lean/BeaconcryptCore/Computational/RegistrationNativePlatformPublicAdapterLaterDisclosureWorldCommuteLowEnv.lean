-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowCore
/-! Per-low-query commutation of the route-A' World client: the environment commands.

An environment command of the World client lowers its native command exactly as the Codex first program does and runs each low query through the annotated environment step, so both sides simulate the same low program. For one low query whose World-external callback and archival callback agree in the sense of `LaterDisclosureWorldCommuteLocal.Step` (A-FA-16b..A-FA-16f) in both Accept-exposure modes, the annotated environment step and the common view-level step agree under the views (`annotated_view`): the callback outcomes agree after the analysis projection by the step's commutation and input congruence, and the two archives receive the same captured fields, so their disclosed sets agree once the startup fields are added. Every low query an environment command can reach satisfies this (`LaterDisclosureWorldNeutralBeacon.env_query_step`, `env_record_free`), so the whole environment command agrees with the common native step under the views (`env_commute`) from every joint state whose construction record and startup client are the fixed ones. -/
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
  jointRunA codexRun jointRun joint Step)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- Reading a disclosed archive back as a list and appending captured fields discloses, together with the startup fields, exactly what the original archive with the same captures discloses. -/
theorem disclose_reread (archive : Archive) (start : Reveal) (first second : Archive) :
    disclose ((disclose archive ∪ start).toList ++ first ++ second) ∪ start = disclose (archive ++ first ++ second) ∪ start := by
  ext entry
  simp only [disclose, List.toFinset_append, Finset.toList_toFinset, Finset.mem_union, List.mem_toFinset]
  tauto

/-- The captured fields are blind to the analysis projection. -/
theorem current_maskE (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (e : State n mlSource KemSK P) : current created (maskE e) = current created e := rfl

section Env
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

/-- The common view-level low step unfolded: the archival family in the mode of the viewed parsed-Accept ordinal, from the viewed state, with the disclosed archive read back as a list and the captures appended, viewed. -/
theorem implLow_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (x : View n mlSource KemSK P) :
    (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept start query).run x =
      Prod.map id (viewC created start) <$>
        ((fun r => (r.1, (r.2, x.2.toList ++ fields created (native zeroRoots x.1.1) ++ current created r.2.1))) <$>
          (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created
            selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
            reserveRegistration reservePeer erased helper (decide (x.1.1.parsedAccepts = selectedAccept)) query)).run x.1) := by
  change Prod.map id (viewC created start) <$> (codexLow setup checks representation created selected prepared wire route reserveFrame writer
    credential keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run (x.1, x.2.toList) = _
  rw [codexLow_run]

/-- One annotated low query whose World-external and archival callbacks are a `Step` in both exposure modes agrees with the common view-level step under the views, from every joint state with the fixed construction record. -/
theorem annotated_view (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (step : ∀ exposed : Bool, Step
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family (n := n) setup checks representation created selected
        prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration reservePeer
        erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) exposed query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created selected
        prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper exposed query))
    (s : JointA n mlSource KemSK P) (fixed : s.1.created = created) :
    Prod.map id (viewJ created start) <$>
        (jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer
          credential keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared
          query)).run s =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start query).run (viewJ created start s) := by
  obtain ⟨⟨entry, archive, created', start'⟩, w⟩ := s
  dsimp only at fixed
  subst fixed
  rw [jointAnnotated_run, implLow_run]
  have commute := (step (decide (entry.parsedAccepts = selectedAccept))).commutes (entry, w)
  have input := (step (decide (entry.parsedAccepts = selectedAccept))).input (joint (entry, w))
  let post : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (State n mlSource KemSK P × EntryCache) →
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × View n mlSource KemSK P := fun r =>
    (r.1, (r.2, disclose (archive ++ fields created' (native zeroRoots entry) ++ current created' r.2.1) ∪ baseOf created' start))
  calc _ = post <$> (Prod.map id (maskJ ∘ joint) <$> (jointRun
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family (n := n) setup checks representation created' selected
            prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration
            reservePeer erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false)
            (decide (entry.parsedAccepts = selectedAccept)) query)).run (entry, w)) := by
        simp only [Functor.map_map]
        rfl
    _ = post <$> (Prod.map id maskJ <$> (codexRun
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created' selected
            prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
            reserveRegistration reservePeer erased helper (decide (entry.parsedAccepts = selectedAccept)) query)).run
          (maskJ (joint (entry, w)))) := by
        rw [commute, input]
    _ = _ := by
        simp only [Functor.map_map]
        congr 1
        funext r
        show (r.1, (maskJ r.2, disclose (archive ++ fields created' (native zeroRoots entry) ++ current created' r.2.1) ∪
            baseOf created' start)) = (r.1, (maskJ r.2, disclose ((disclose archive ∪ baseOf created' start).toList ++
            fields created' (native zeroRoots entry) ++ current created' r.2.1) ∪ baseOf created' start))
        rw [disclose_reread]

/-- An annotated low query of the known environment keeps the construction record and the startup client. -/
theorem annotated_fixed (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (s : JointA n mlSource KemSK P) :
    ∀ r ∈ support ((jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation
      writer credential keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared
      query)).run s), r.2.1.created = s.1.created ∧ r.2.1.start = s.1.start := by
  obtain ⟨a, w⟩ := s
  intro r reached
  rw [jointAnnotated_run, support_map] at reached
  obtain ⟨inner, -, rfl⟩ := reached
  exact ⟨rfl, rfl⟩

/-- An environment command of the World client agrees with the common native step under the views, from every joint state with the fixed construction record (memo section 7 `env_commute`). -/
theorem env_commute (command : RegistrationNativeEntropyInterface.EnvQuery) (s : JointA n mlSource KemSK P)
    (fixed : s.1.created = created) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr command.val)).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr command.val)).run (viewJ created start s) := by
  rw [jointLow_env]
  exact map_run_allowed _ _ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow
    (fun s => s.1.created = created) (viewJ created start)
    (fun query s _ before r reached => (annotated_fixed setup checks representation writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query s r reached).1.trans before)
    (fun query s environment before => annotated_view setup checks representation created start writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame query
      (fun exposed => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step setup checks representation
        created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper exposed query environment) s before)
    _ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free command) s fixed

end Env

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.disclose_reread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.disclose_reread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current_maskE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current_maskE

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implLow_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implLow_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.env_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.env_commute
