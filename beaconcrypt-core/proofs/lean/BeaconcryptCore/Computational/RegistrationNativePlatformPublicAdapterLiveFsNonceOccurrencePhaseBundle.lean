-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerPhaseOrder

/-! Actual Bundle callbacks retain owner phase markers; its fresh-only controller then supplies the forward lifetime step internally, with original signing, writing and refusal behavior. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeBeaconFrontend
variable {source : RegistrationNativeMldsa.Source} {ι κ A B : Type} {spec : OracleSpec ι} {target : OracleSpec κ}

private theorem bundle_marks_lift (work : OracleComp target A) (owners : RegistrationNativeBeaconFrontend.State source)
    (result : A × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((StateT.lift work : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) A).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  simp only [StateT.run_lift, mem_support_bind_iff] at supported
  obtain ⟨value, _, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

private theorem bundle_marks_bind
    (first : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) A)
    (next : A → StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) B)
    (firstFrame : ∀ owners result, result ∈ support (first.run owners) → ownerMarks result.2 = ownerMarks owners)
    (nextFrame : ∀ value owners result, result ∈ support ((next value).run owners) → ownerMarks result.2 = ownerMarks owners)
    (owners : RegistrationNativeBeaconFrontend.State source) (result : B × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((first >>= next).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨value, middle⟩, firstSupported, nextSupported⟩ := supported
  exact (nextFrame value middle result nextSupported).trans (firstFrame owners (value, middle) firstSupported)

private theorem bundle_marks_simulate
    (implementation : QueryImpl spec (StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target)))
    (frames : ∀ query owners result, result ∈ support ((implementation query).run owners) →
      ownerMarks result.2 = ownerMarks owners)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source)
    (result : A × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((simulateQ implementation work).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  induction work using OracleComp.inductionOn generalizing owners result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at supported
    exact bundle_marks_bind _ _ (frames query) (fun value => ih value) owners result supported

private theorem bundle_marks_pure {Value : Type} (value : Value)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : Value × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((pure value : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) Value).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {E KemSK I : Type} {base : OracleSpec I}

/-- Every actual outgoing callback retains the complete ordered owner handle/phase-rank marker list. -/
theorem bundle_outgoing_marks (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RegistrationBeaconInitExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support
      ((Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner query).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  rcases query with query | request
  · cases query with
    | hash request => exact bundle_marks_lift _ owners result supported
    | sign key message random =>
      simp only [Component.BeaconBundle.outgoing, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
  · classical
    by_cases same : request.public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519
    · simp only [Component.BeaconBundle.outgoing, same, ite_true, StateT.run_bind, StateT.run_modify,
        StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      cases found : owners[index]? with
      | none => rfl
      | some current => exact owner_marks_set owners index current _ found rfl rfl
    · simp only [Component.BeaconBundle.outgoing, same, ite_false, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl

/-- The original Init encoder keeps native phase markers while retaining all actual lower writer effects. -/
theorem bundle_encoder_marks (view : registration.InitView)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((Component.BeaconBundle.encoder (n := n) (E := E) (KemSK := KemSK) view).run owners)) :
    ownerMarks result.2 = ownerMarks owners :=
  bundle_marks_lift _ owners result supported


/-- The complete original publication retains phase markers through both SAME actual callback families. -/
theorem bundle_publication_marks (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support
      ((RegistrationNativePlatformBeaconPublication.begin
        (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
        Component.BeaconBundle.encoder control inputs coins pin).run owners)) :
    ownerMarks result.2 = ownerMarks owners := by
  let encodeSpec : OracleSpec registration.InitView :=
    OracleSpec.ofFn (fun _ => RustM (core.option.Option (alloc.vec.Vec U8)))
  let publicationSpec := RegistrationBeaconInitExecutor.Spec + encodeSpec
  let implementation : QueryImpl publicationSpec
      (StateT (RegistrationNativeBeaconFrontend.State source)
        (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
    | .inl query => Component.BeaconBundle.outgoing setup index owner query
    | .inr view => Component.BeaconBundle.encoder view
  let original : QueryImpl RegistrationBeaconInitExecutor.Spec (OracleComp publicationSpec) :=
    fun query => publicationSpec.query (.inl query)
  let encode : registration.InitView → OracleComp publicationSpec (RustM (core.option.Option (alloc.vec.Vec U8))) :=
    fun view => publicationSpec.query (.inr view)
  let work := RegistrationNativePlatformBeaconPublication.begin original encode control inputs coins pin
  have same : simulateQ implementation work = RegistrationNativePlatformBeaconPublication.begin
      (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      Component.BeaconBundle.encoder control inputs coins pin := by
    simpa only [original, encode, simulateQ_spec_query] using
      (RegistrationNativePlatformBeaconPublication.begin_interpret implementation original encode control inputs coins pin)
  rw [← same] at supported
  apply bundle_marks_simulate implementation _ work owners result supported
  intro query before actual actualSupported
  cases query with
  | inl query => exact bundle_outgoing_marks setup index owner query before actual actualSupported
  | inr view => exact bundle_encoder_marks view before actual actualSupported


private theorem bundle_marks_at (before after : RegistrationNativeBeaconFrontend.State source)
    (keeps : ownerMarks after = ownerMarks before) (index : Nat) (owner : Owner source)
    (found : before[index]? = some owner) :
    ∃ reached, after[index]? = some reached ∧ reached.kemHandle = owner.kemHandle ∧
      phaseRank reached.phase = phaseRank owner.phase := by
  have marker : (ownerMarks after)[index]? = some (owner.kemHandle, phaseRank owner.phase) := by
    rw [keeps]
    simp only [ownerMarks, List.getElem?_map, found, Option.map_some]
  simp only [ownerMarks, List.getElem?_map] at marker
  cases actual : after[index]? with
  | none => simp only [actual, Option.map_none] at marker; cases marker
  | some reached =>
    simp only [actual, Option.map_some, Option.some.injEq, Prod.mk.injEq] at marker
    exact ⟨reached, rfl, marker⟩

private def BundleFreshAt (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) : Prop :=
  ∀ owner, owners[index]? = some owner → phaseRank owner.phase = 0

private theorem bundle_marks_fresh (before after : RegistrationNativeBeaconFrontend.State source)
    (keeps : ownerMarks after = ownerMarks before) (index : Nat)
    (fresh : BundleFreshAt before index) : BundleFreshAt after index := by
  intro owner found
  obtain ⟨original, wasFound, _, rank⟩ := bundle_marks_at after before keeps.symm index owner found
  rw [← rank]
  exact fresh original wasFound

private def phaseAfterBundle (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) :
    StateT (RegistrationNativeBeaconFrontend.State source)
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) (RustM (Option (alloc.vec.Vec U8))) :=
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
      modify fun owners => match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .initSent finished.pending oneTime}
      let _ ← StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
        (.inl (.inl (.inr (.advanceOwner owner.worldOwner .initSent)))))
      pure (.ok (some finished.encoded))


private theorem phase_after_bundle_forward (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)))
    (owners : RegistrationNativeBeaconFrontend.State source) (fresh : BundleFreshAt owners index)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((phaseAfterBundle (n := n) (E := E) (KemSK := KemSK) index owner oneTime published).run owners)) :
    OwnersAdvance owners result.2 := by
  cases published with
  | fail error => exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
  | div => exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
  | ok outcome =>
    cases outcome with
    | Err aborted => exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
    | Ok finished =>
      simp only [phaseAfterBundle, StateT.run_bind, StateT.run_modify, pure_bind] at supported
      let changed := match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .initSent finished.pending oneTime}
      have advanced : OwnersAdvance owners changed := by
        apply owners_advance_phase_update owners index (.initSent finished.pending oneTime)
        intro current found
        rw [fresh current found]
        exact Nat.zero_le _
      have kept : ownerMarks result.2 = ownerMarks changed := by
        exact bundle_marks_bind
          (StateT.lift ((liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
            (.inl (.inl (.inr (.advanceOwner owner.worldOwner .initSent)))))) :
              OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) _))
          (fun _ => pure (.ok (some finished.encoded) : RustM (Option (alloc.vec.Vec U8))))
          (fun entering actual actualSupported => bundle_marks_lift _ entering actual actualSupported)
          (fun value entering actual actualSupported => bundle_marks_pure _ entering actual actualSupported)
          changed result supported
      exact owners_advance_trans owners changed result.2 advanced (owners_advance_of_marks _ _ kept)

private theorem active_bundle_forward (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source)
    (sample : StateT (RegistrationNativeBeaconFrontend.State source)
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) PqxdhJointGapDh.ScalarBytes)
    (sampleFrame : ∀ owners result, result ∈ support (sample.run owners) → ownerMarks result.2 = ownerMarks owners)
    (owners : RegistrationNativeBeaconFrontend.State source) (fresh : BundleFreshAt owners index)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((do
      let oneTime ← sample
      let published ← RegistrationNativePlatformBeaconPublication.begin
        (Component.BeaconBundle.outgoing setup index owner) Component.BeaconBundle.encoder
        ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
      phaseAfterBundle index owner oneTime published).run owners)) :
    OwnersAdvance owners result.2 := by
  rw [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨oneTime, afterSample⟩, sampled, continued⟩ := supported
  rw [StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨⟨published, afterPublication⟩, publishedSupport, finalSupport⟩ := continued
  have firstMarks := sampleFrame owners (oneTime, afterSample) sampled
  have secondMarks := bundle_publication_marks setup index owner _ _ _ _ afterSample
    (published, afterPublication) publishedSupport
  have keeps := secondMarks.trans firstMarks
  have reachedFresh := bundle_marks_fresh owners afterPublication keeps index fresh
  exact owners_advance_trans owners afterPublication result.2 (owners_advance_of_marks _ _ keeps)
    (phase_after_bundle_forward index owner oneTime published afterPublication reachedFresh result finalSupport)

/-- The literal Bundle controller internally permits a pending transition only from its two actual fresh phases. -/
theorem bundle_program_forward (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((Component.BeaconBundle.program (n := n) (E := E) (KemSK := KemSK) setup index).run owners)) :
    OwnersAdvance owners result.2 := by
  unfold Component.BeaconBundle.program at supported
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
  | some owner =>
    have freshAt (zero : phaseRank owner.phase = 0) : BundleFreshAt owners index := by
      intro current currentFound
      have equal : current = owner := Option.some.inj (currentFound.symm.trans found)
      simpa only [equal] using zero
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      apply active_bundle_forward setup index owner _ _ owners (freshAt (by rw [phase]; rfl)) result supported
      intro before actual actualSupported
      exact bundle_marks_simulate _ (fun query entering returned => bundle_marks_lift _ entering returned)
        PqxdhJointGapDh.sampleScalar before actual actualSupported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact active_bundle_forward setup index owner _
        (fun before actual => bundle_marks_pure scalar before actual) owners (freshAt (by rw [phase]; rfl)) result supported
    | initSent pending scalar =>
      simp only [found, phase] at supported
      exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
    | established completed =>
      simp only [found, phase] at supported
      exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)
    | aborted control =>
      simp only [found, phase] at supported
      exact owners_advance_of_marks _ _ (bundle_marks_pure _ owners result supported)

variable {P : Type}
private theorem phase_bundle_reply_supported (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (work : OracleComp spec A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) : result.1 ∈ support work := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp only [support_pure, Set.mem_singleton_iff]
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, _, continued⟩ := supported
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query _ _, ih reply middle result continued⟩


variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual full-state Bundle internally commits a forward native owner list over its SAME reached lower state. -/
theorem bundle_owner_forward (index : Nat) (before : State n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  have originalRaw := phase_bundle_reply_supported _ _ _ original originalSupported
  exact bundle_program_forward setup index (maskNative before.1.1).beacons original.1 originalRaw

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_marks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_marks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_marks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_marks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_marks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_marks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_owner_forward

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_marks includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_marks includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_marks includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_marks,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_marks]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_marks]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_forward]
