-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBeaconBirthCredit

/-! Atom origin in the actual saved-owner Beacon agreement is derived from the entered primitive replies and the literal Word driver. Only successful encapsulation/decapsulation can replace its word. The nonselected saved-owner callbacks exclude those atom replies, retaining all local owners, environment, observations and reached Word states, including early decapsulation before encapsulation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame Spec step advance continueWith)
variable {S1 S2 S3 J : Type} {targetSpec : OracleSpec J}

private abbrev TripleM (S1 S2 S3 : Type) (targetSpec : OracleSpec J) :=
  StateT S1 (StateT S2 (StateT S3 (OracleComp targetSpec)))

private def TripleRepliesNoAtom (implementation : QueryImpl Spec (TripleM S1 S2 S3 targetSpec))
    (owners : S1) (environment : S2) (before : S3) : Prop :=
  (∀ request word (result : ((Spec.Range (.encapsulate request, word) × S1) × S2) × S3),
    result ∈ support ((((implementation (.encapsulate request, word)).run owners).run environment).run before) →
      ∀ ciphertext, result.1.1.1 ≠ some (ciphertext, Word.atom)) ∧
  (∀ request word (result : ((Spec.Range (.decapsulate request, word) × S1) × S2) × S3),
    result ∈ support ((((implementation (.decapsulate request, word)).run owners).run environment).run before) →
      result.1.1.1 ≠ some Word.atom)

private theorem beacon_advance_word (word : Word) (resumed : RustM agreement.AgreementEffect) (final : Frame)
    (successful : advance word resumed = .ok final) : final.word = word := by
  cases resumed with
  | fail error => cases successful
  | div => cases successful
  | ok phase => cases successful; rfl

private theorem beacon_continue_success {Input : Type}
    (implementation : QueryImpl Spec (TripleM S1 S2 S3 targetSpec))
    (getter : RustM Input) (next : Input → OracleComp Spec (RustM Frame))
    (owners : S1) (environment : S2) (before : S3)
    (result : ((RustM Frame × S1) × S2) × S3) (final : Frame)
    (supported : result ∈ support ((((simulateQ implementation (continueWith getter next)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok final) :
    ∃ input, getter = .ok input ∧ result ∈ support ((((simulateQ implementation (next input)).run owners).run environment).run before) := by
  cases getter with
  | fail error =>
    simp only [continueWith, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | div =>
    simp only [continueWith, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | ok input => exact ⟨input, rfl, supported⟩

private theorem beacon_query_advance_word
    (implementation : QueryImpl Spec (TripleM S1 S2 S3 targetSpec)) (query : Spec.Domain)
    (resume : Spec.Range query → RustM agreement.AgreementEffect) (word : Word)
    (owners : S1) (environment : S2) (before : S3)
    (result : ((RustM Frame × S1) × S2) × S3) (final : Frame)
    (supported : result ∈ support ((((simulateQ implementation (do
      let reply ← (Spec.query query : OracleComp Spec (Spec.Range query))
      pure (advance word (resume reply)))).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok final) : final.word = word := by
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨reply, reachedOwners⟩, reachedEnv⟩, reached⟩, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact beacon_advance_word word (resume reply) final successful

private theorem beacon_step_no_atom
    (implementation : QueryImpl Spec (TripleM S1 S2 S3 targetSpec))
    (owners : S1) (environment : S2) (before : S3)
    (callbacks : TripleRepliesNoAtom implementation owners environment before) (frame final : Frame)
    (literal : frame.word ≠ .atom) (result : ((RustM Frame × S1) × S2) × S3)
    (supported : result ∈ support ((((simulateQ implementation (step frame)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok final) : final.word ≠ .atom := by
  rcases frame with ⟨skeleton, word⟩
  cases skeleton with
  | ConvertPublic original | Dh original | RootKdf original =>
    obtain ⟨request, _, called⟩ := beacon_continue_success implementation _ _ owners environment before result final supported successful
    have kept := beacon_query_advance_word implementation _ _ word owners environment before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | ConvertSecret original =>
    let pending : agreement.SecretConversionPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    obtain ⟨request, _, called⟩ := beacon_continue_success implementation pending.secret_role (fun request => do
      let reply ← (Spec.query (.convertSecret request, word) : OracleComp Spec Bool)
      pure (advance word (pending.resume reply))) owners environment before result final supported successful
    have kept := beacon_query_advance_word implementation _ _ word owners environment before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | GenerateEphemeral original =>
    let pending : agreement.EphemeralPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    obtain ⟨request, _, called⟩ := beacon_continue_success implementation pending.role (fun request => do
      let reply ← (Spec.query (.generate request, word) : OracleComp Spec (core.option.Option (Array U8 32#usize)))
      pure (advance word (pending.resume reply))) owners environment before result final supported successful
    have kept := beacon_query_advance_word implementation _ _ word owners environment before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | Encapsulate original =>
    obtain ⟨request, _, called⟩ := beacon_continue_success implementation _ _ owners environment before result final supported successful
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨⟨⟨reply, reachedOwners⟩, reachedEnv⟩, reached⟩, queried, returned⟩ := called
    cases reply with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := beacon_advance_word word _ final successful
      exact fun atom => literal (kept.symm.trans atom)
    | some actual =>
      rcases actual with ⟨ciphertext, actualWord⟩
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := beacon_advance_word actualWord _ final successful
      intro atom
      have same : actualWord = .atom := kept.symm.trans atom
      exact (callbacks.1 request word (((some (ciphertext, actualWord), reachedOwners), reachedEnv), reached) queried ciphertext)
        (congrArg (fun returnedWord => some (ciphertext, returnedWord)) same)
  | Decapsulate original =>
    obtain ⟨request, _, called⟩ := beacon_continue_success implementation _ _ owners environment before result final supported successful
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨⟨⟨reply, reachedOwners⟩, reachedEnv⟩, reached⟩, queried, returned⟩ := called
    cases reply with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := beacon_advance_word word _ final successful
      exact fun atom => literal (kept.symm.trans atom)
    | some actualWord =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := beacon_advance_word actualWord _ final successful
      exact fun atom => callbacks.2 request word (((some actualWord, reachedOwners), reachedEnv), reached) queried
        (congrArg some (kept.symm.trans atom))
  | Rejected aborted | ServerComplete completed | BeaconComplete completed =>
    simp only [step, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact literal

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
variable (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

private theorem beacon_old_actual_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      (fun result => (((result.1, owners),
        {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
          (before.1, result.2))) <$>
        (simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2 := by
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind]
  change (fun result => (((result.1, owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), result.2)) <$>
    ((fun result => (result.1, (before.1, result.2))) <$>
      (simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2) = _
  simp only [Functor.map_map]

private theorem actual_beacon_replies_no_atom (ordinary : owner.kemHandle ≠ selected)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    TripleRepliesNoAtom (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime)
      owners environment before := by
  constructor
  · intro request word result supported ciphertext atom
    rw [beacon_old_actual_run] at supported
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon] at supported
    subst result
    cases atom
  · intro request word result supported atom
    rw [beacon_old_actual_run] at supported
    cases request with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon] at supported
      subst result
      cases atom
    | some ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, support_map] at supported
      obtain ⟨actual, queried, rfl⟩ := supported
      erw [simulateQ_map, simulateQ_liftM_query, StateT.run_map, support_map] at queried
      obtain ⟨raw, rawSupported, rfl⟩ := queried
      have atomRaw : raw.1 = some Word.atom := by
        cases choice : raw.1 <;> simp_all [RegistrationAgreementRoot.nativeOption]
      have rawActual : raw ∈ support (Component.routedKem setup selected pairs publicKey challenge exposed
          (.inr (.inl (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)))) before.2) := by
        simpa [QueryImpl.mapQuery, Component.BeaconFinish.beaconKernel, StateT.run] using rawSupported
      have origin := component_decaps_atom setup selected owner.kemHandle pairs publicKey challenge
        (PqxdhPhase2InputBytes.ciphertext ciphertext) exposed before.2 raw rawActual atomRaw
      exact ordinary origin.1

/-- The actual nonselected saved-owner step supplies its own reply exclusions, including early decapsulation. -/
theorem observed_beacon_step_no_atom (ordinary : owner.kemHandle ≠ selected)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (frame final : Frame) (literal : frame.word ≠ .atom)
    (result : ((RustM Frame × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok final) : final.word ≠ .atom :=
  beacon_step_no_atom _ owners environment before
    (actual_beacon_replies_no_atom setup selected pairs publicKey challenge exposed owner oneTime ordinary owners environment before)
    frame final literal result supported successful

private theorem triple_old_driver_run {B : Type}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (TripleM S1 S2 S3 targetSpec))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec B) :
    simulateQ implementation (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work) =
      simulateQ (fun query => implementation (.inr query)) work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : implementation ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift =
      (fun query => implementation (.inr query)) := by
    funext query
    exact simulateQ_spec_query implementation (.inr query)
  rw [same]

/-- The actual nonselected saved-owner driver cannot introduce an atom in any entered step. -/
theorem observed_beacon_driver_no_atom (rootIndex fuel : Nat) (ordinary : owner.kemHandle ≠ selected)
    (frame : Frame) (literal : frame.word ≠ .atom)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok outcome) : rootOutcomeWord outcome ≠ .atom := by
  induction fuel generalizing frame owners environment before result outcome with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact literal
  | succ fuel ih =>
    cases skeleton : frame.skeleton
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, _, returned⟩ := supported
      subst result
      cases successful
      exact literal
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_bind, StateT.run_bind, triple_old_driver_run, mem_support_bind_iff] at supported
      obtain ⟨⟨⟨⟨actual, reachedOwners⟩, reachedEnv⟩, reached⟩, actualSupported, continued⟩ := supported
      cases actual with
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        cases successful
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        cases successful
      | ok next =>
        have kept := observed_beacon_step_no_atom setup selected pairs publicKey challenge exposed owner oneTime
          ordinary owners environment before frame next literal (((.ok next, reachedOwners), reachedEnv), reached) actualSupported rfl
        exact ih next kept reachedOwners reachedEnv reached result outcome continued successful

/-- The literal Beacon entry starts with its actual non-atom word and the SAME saved-owner driver. -/
theorem observed_beacon_entry_no_atom (rootIndex : Nat) (ordinary : owner.kemHandle ≠ selected)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok outcome) : rootOutcomeWord outcome ≠ .atom := by
  cases entered : agreement.begin_beacon_agreement authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact observed_beacon_driver_no_atom setup selected pairs publicKey challenge exposed owner oneTime
      rootIndex 9 ordinary ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩
      (by intro impossible; cases impossible) owners environment before result outcome supported successful

/-- An atom-bearing actual Beacon entry internally identifies the selected saved private handle. -/
theorem observed_beacon_entry_atom_handle (rootIndex : Nat)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before))
    (successful : result.1.1.1 = .ok outcome) (atom : rootOutcomeWord outcome = .atom) :
    owner.kemHandle = selected := by
  by_contra ordinary
  exact observed_beacon_entry_no_atom setup selected pairs publicKey challenge exposed owner oneTime rootIndex ordinary
    authenticated owners environment before result outcome supported successful atom

private theorem triple_full_result_support {K B : Type} {original : OracleSpec K}
    (implementation : QueryImpl original (TripleM S1 S2 S3 targetSpec)) (work : OracleComp original B)
    (owners : S1) (environment : S2) (before : S3) (result : ((B × S1) × S2) × S3)
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    result.1.1.1 ∈ support work := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp only [support_pure, Set.mem_singleton_iff]
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, reachedOwners⟩, reachedEnv⟩, reached⟩, _, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, mem_support_query query reply, ih reply reachedOwners reachedEnv reached result continued⟩

/-- The atom-tagged completed reference belongs to that same entered Beacon driver and saved owner. -/
theorem observed_beacon_reference_atom_handle (rootIndex : Nat)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (afterOwners : RegistrationNativeBeaconFrontend.State source) (afterEnv : Env)
    (after : List (Option CellService.Handle) × State n source P KemSK)
    (supported : (((RustM.ok (.completed word (.beacon ready)), afterOwners), afterEnv), after) ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before))
    (atom : ready.reference.word = .atom) : owner.kemHandle = selected := by
  have raw := triple_full_result_support
    (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    owners environment before (((RustM.ok (.completed word (.beacon ready)), afterOwners), afterEnv), after) supported
  have associated := root_beacon_entry_reference_word authenticated (.completed word (.beacon ready)) raw
  change ready.reference.word = word at associated
  exact observed_beacon_entry_atom_handle setup selected pairs publicKey challenge exposed owner oneTime rootIndex
    authenticated owners environment before (((RustM.ok (.completed word (.beacon ready)), afterOwners), afterEnv), after)
    (.completed word (.beacon ready)) supported rfl (associated.symm.trans atom)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_step_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_step_no_atom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_step_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_decaps_atom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_driver_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_driver_no_atom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_driver_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_step_no_atom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_no_atom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_driver_no_atom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_atom_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_atom_handle

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_atom_handle includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_no_atom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_reference_atom_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_reference_atom_handle

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_reference_atom_handle includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_atom_handle, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_reference_word]
