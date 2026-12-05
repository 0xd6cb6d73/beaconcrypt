-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBundleFrame

/-! Bundle preserves the ordered private-handle map through real signing histories and phase changes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeBeaconFrontend
variable {source : RegistrationNativeMldsa.Source} {ι κ A B : Type} {spec : OracleSpec ι} {target : OracleSpec κ}

private theorem handles_lift (work : OracleComp target A) (owners : RegistrationNativeBeaconFrontend.State source)
    (result : A × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((StateT.lift work : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) A).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  simp only [StateT.run_lift, mem_support_bind_iff] at supported
  obtain ⟨value, _, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

private theorem handles_bind
    (first : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) A)
    (next : A → StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) B)
    (firstFrame : ∀ owners result, result ∈ support (first.run owners) → result.2.map Owner.kemHandle = owners.map Owner.kemHandle)
    (nextFrame : ∀ value owners result, result ∈ support ((next value).run owners) → result.2.map Owner.kemHandle = owners.map Owner.kemHandle)
    (owners : RegistrationNativeBeaconFrontend.State source) (result : B × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((first >>= next).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨value, middle⟩, firstSupported, nextSupported⟩ := supported
  exact (nextFrame value middle result nextSupported).trans (firstFrame owners (value, middle) firstSupported)

private theorem handles_simulate
    (implementation : QueryImpl spec (StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target)))
    (frames : ∀ query owners result, result ∈ support ((implementation query).run owners) →
      result.2.map Owner.kemHandle = owners.map Owner.kemHandle)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source)
    (result : A × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((simulateQ implementation work).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  induction work using OracleComp.inductionOn generalizing owners result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at supported
    exact handles_bind _ _ (frames query) (fun value => ih value) owners result supported

private theorem handles_pure {Value : Type} (value : Value)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : Value × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((pure value : StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp target) Value).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {E KemSK I : Type} {base : OracleSpec I}

/-- Every actual outgoing callback retains the complete ordered owner-handle map. -/
theorem bundle_outgoing_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RegistrationBeaconInitExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support
      ((Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner query).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  rcases query with query | request
  · cases query with
    | hash request => exact handles_lift _ owners result supported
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
      | some current => exact owner_handles_map_set owners index current _ found rfl
    · simp only [Component.BeaconBundle.outgoing, same, ite_false, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl

/-- The original Init encoder keeps local owners while retaining all actual lower writer effects. -/
theorem bundle_encoder_handles (view : registration.InitView)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((Component.BeaconBundle.encoder (n := n) (E := E) (KemSK := KemSK) view).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle :=
  handles_lift _ owners result supported

/-- The complete original publication retains handles through both actual callback families. -/
theorem bundle_publication_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support
      ((RegistrationNativePlatformBeaconPublication.begin
        (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
        Component.BeaconBundle.encoder control inputs coins pin).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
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
  apply handles_simulate implementation _ work owners result supported
  intro query before actual actualSupported
  cases query with
  | inl query => exact bundle_outgoing_handles setup index owner query before actual actualSupported
  | inr view => exact bundle_encoder_handles view before actual actualSupported

private def afterBundle (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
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

private theorem after_bundle_handles (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)))
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((afterBundle (n := n) (E := E) (KemSK := KemSK) index owner oneTime published).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  cases published with
  | fail error => exact handles_pure _ owners result supported
  | div => exact handles_pure _ owners result supported
  | ok value =>
    cases value with
    | Err previous => exact handles_pure _ owners result supported
    | Ok finished =>
      apply handles_bind _ _ _ _ owners result supported
      · intro before actual actualSupported
        simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at actualSupported
        subst actual
        cases found : before[index]? with
        | none => rfl
        | some current => exact owner_handles_map_set before index current _ found rfl
      · intro unitReply before actual actualSupported
        exact handles_bind _ _ (fun entering returned => handles_lift _ entering returned)
          (fun value entering returned => handles_pure _ entering returned) before actual actualSupported

private theorem active_bundle_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source)
    (sample : StateT (RegistrationNativeBeaconFrontend.State source)
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) PqxdhJointGapDh.ScalarBytes)
    (sampleFrame : ∀ owners result, result ∈ support (sample.run owners) → result.2.map Owner.kemHandle = owners.map Owner.kemHandle)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((do
      let oneTime ← sample
      let published ← RegistrationNativePlatformBeaconPublication.begin
        (Component.BeaconBundle.outgoing setup index owner) Component.BeaconBundle.encoder
        ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
      afterBundle index owner oneTime published).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  apply handles_bind _ _ sampleFrame _ owners result supported
  intro oneTime before actual actualSupported
  exact handles_bind _ _
    (fun entering returned => bundle_publication_handles setup index owner _ _ _ _ entering returned)
    (fun published entering returned => after_bundle_handles index owner oneTime published entering returned)
    before actual actualSupported

/-- All raw Bundle outcomes preserve the stored private-handle map through real publication and phase updates. -/
theorem bundle_program_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (supported : result ∈ support ((Component.BeaconBundle.program (n := n) (E := E) (KemSK := KemSK) setup index).run owners)) :
    result.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  unfold Component.BeaconBundle.program at supported
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact handles_pure _ owners result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      apply active_bundle_handles setup index owner _ _ owners result supported
      intro before actual actualSupported
      exact handles_simulate _ (fun query entering returned => handles_lift _ entering returned)
        PqxdhJointGapDh.sampleScalar before actual actualSupported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact active_bundle_handles setup index owner _ (fun before actual => handles_pure scalar before actual) owners result supported
    | initSent pending scalar =>
      simp only [found, phase] at supported
      exact handles_pure _ owners result supported
    | established completed =>
      simp only [found, phase] at supported
      exact handles_pure _ owners result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact handles_pure _ owners result supported

variable {P : Type}

private theorem reply_supported (implementation : QueryImpl spec (ServiceM n source P KemSK))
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

private theorem restricted_provider_frame (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (allowed : spec.Domain → Prop)
    (frames : ∀ query, allowed query → ∀ before result, result ∈ support ((implementation query).run before) → result.2.1.2 = before.1.2)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.2 = before.1.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    have allowedHead := (allQueriesSatisfy_query_bind_iff _ _ _).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply (allowedHead.2 reply) middle result continued).trans
      (frames query allowedHead.1 before (reply, middle) queried)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every World/writer query actually permitted in Bundle retains the same complete provider. -/
theorem bundle_handler_provider_frame (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    result.2.1.2 = before.1.2 := by
  rcases query with (query | query) | query
  · exact world_provider_frame query before result supported
  · cases allowed
  · exact native_provider_frame _ before result supported

/-- Actual Bundle commits its returned owners over the same reached pool on every Rust/writer outcome. -/
theorem bundle_handles (index : Nat) (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  have originalRaw := reply_supported _ _ _ original originalSupported
  have ownerMap := bundle_program_handles setup index (maskNative before.1.1).beacons original.1 originalRaw
  have providerFrame := restricted_provider_frame
    (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
    RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
    (bundle_handler_provider_frame setup checks representation created selected pairs publicKey challenge writer)
    ((Component.BeaconBundle.program setup index).run (maskNative before.1.1).beacons)
    (Component.BeaconBundle.program_queries setup index (maskNative before.1.1).beacons)
    ((maskNative before.1.1, before.1.2), before.2) original originalSupported
  change OwnerHandles original.1.2 original.2.1.2.1.1.keys.length
  unfold OwnerHandles
  rw [ownerMap, providerFrame]
  exact held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication.begin_interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_outgoing_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_encoder_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_publication_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries]
