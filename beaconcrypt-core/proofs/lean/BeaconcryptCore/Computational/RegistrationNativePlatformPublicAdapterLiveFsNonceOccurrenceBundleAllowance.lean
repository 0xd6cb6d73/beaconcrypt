-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceCreationAllowance

/-! Actual Bundle uses only administrative World calls and its original writer. Its stronger query property is derived from the literal coin/publication/phase program, rather than assuming a table frame from the older World-only scope. The same inactive phase advance and reached native rejoin are retained in the physical allowance payment. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B J : Type} {base : OracleSpec I} {spec : OracleSpec J}

/-- Actual Bundle World queries are administrative, classical calls are absent, and the original writer remains unrestricted. -/
def bundleAdministrative : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl (.inl query) => administrativeEffect query = true
  | .inl (.inr _) => False
  | .inr _ => True

private abbrev BundleM (n : Nat) (source : RegistrationNativeMldsa.Source) (E KemSK A : Type) :=
  StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) A

private def BundleSafe (work : BundleM n source E KemSK A) : Prop :=
  ∀ owners, AllQueriesSatisfy (work.run owners) (bundleAdministrative (n := n) (E := E) (KemSK := KemSK))

private theorem bundle_safe_pure (value : A) : BundleSafe (pure value : BundleM n source E KemSK A) := by
  intro owners
  simp only [StateT.run_pure]
  exact allQueriesSatisfy_pure _ _

private theorem bundle_safe_bind (work : BundleM n source E KemSK A)
    (next : A → BundleM n source E KemSK B)
    (first : BundleSafe work) (later : ∀ value, BundleSafe (next value)) : BundleSafe (work >>= next) := by
  intro owners
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners) (fun result => later result.1 result.2)

private theorem bundle_safe_lift (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (allowed : AllQueriesSatisfy work (bundleAdministrative (n := n) (E := E) (KemSK := KemSK))) :
    BundleSafe (StateT.lift work : BundleM n source E KemSK A) := by
  intro owners
  simp only [StateT.run_lift, bind_pure_comp]
  exact (isQueryBound_map_iff _ _ () _ _).mpr allowed

private theorem bundle_safe_simulate
    (implementation : QueryImpl spec (BundleM n source E KemSK))
    (steps : ∀ query, BundleSafe (implementation query)) (work : OracleComp spec A) :
    BundleSafe (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact bundle_safe_pure value
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bundle_safe_bind _ _ (steps query) ih

private theorem bundle_writer_queries (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec E) A) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformGenericBundle.writerLift (n := n) (KemSK := KemSK)) work)
      (bundleAdministrative (n := n) (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.writerLift,
      allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

private theorem bundle_encoder_safe (view : registration.InitView) :
    BundleSafe (Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK) view) :=
  bundle_safe_lift _ (bundle_writer_queries _)

private theorem bundle_outgoing_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    BundleSafe (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner query) := by
  classical
  rcases query with query | request
  · cases query with
    | hash request =>
      apply bundle_safe_lift
      exact ⟨rfl, fun _ => trivial⟩
    | sign key message random => exact bundle_safe_pure _
  · intro owners
    by_cases same : request.public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519
    · simp only [Component.BeaconBundle.outgoing, ite_eq_left same, StateT.run_bind, StateT.run_modify,
        StateT.run_pure, pure_bind]
      exact allQueriesSatisfy_pure _ _
    · simp only [Component.BeaconBundle.outgoing, ite_eq_right same, StateT.run_pure]
      exact allQueriesSatisfy_pure _ _

private theorem bundle_publication_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) :
    BundleSafe (RegistrationNativePlatformBeaconPublication.begin
      (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      Component.BeaconBundle.encoder control inputs coins pin) := by
  let encodeSpec : OracleSpec registration.InitView := OracleSpec.ofFn (fun _ => RustM (core.option.Option (alloc.vec.Vec U8)))
  let publicationSpec := RegistrationBeaconInitExecutor.Spec + encodeSpec
  let implementation : QueryImpl publicationSpec (BundleM n source E KemSK)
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
  rw [← same]
  exact bundle_safe_simulate implementation (fun query => by
    cases query with
    | inl query => exact bundle_outgoing_safe setup index owner query
    | inr view => exact bundle_encoder_safe view) work

private def administrativeAfterBundle (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) :
    BundleM n source E KemSK (RustM (Option (alloc.vec.Vec U8))) :=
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

private theorem bundle_after_safe (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) :
    BundleSafe (administrativeAfterBundle (n := n) (E := E) (KemSK := KemSK) index owner oneTime published) := by
  cases published with
  | fail error => exact bundle_safe_pure _
  | div => exact bundle_safe_pure _
  | ok outcome => cases outcome with
    | Err previous => exact bundle_safe_pure _
    | Ok finished =>
      apply bundle_safe_bind
      · intro owners
        simp only [StateT.run_modify]
        exact allQueriesSatisfy_pure _ _
      · intro unitReply
        exact bundle_safe_bind _ _ (bundle_safe_lift _ ⟨rfl, fun _ => trivial⟩) (fun _ => bundle_safe_pure _)

private theorem bundle_active_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (owner : Owner source)
    (sample : BundleM n source E KemSK PqxdhJointGapDh.ScalarBytes) (sampleSafe : BundleSafe sample) :
    BundleSafe (do
      let oneTime ← sample
      let published ← RegistrationNativePlatformBeaconPublication.begin
        (Component.BeaconBundle.outgoing setup index owner) Component.BeaconBundle.encoder
        ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
      administrativeAfterBundle index owner oneTime published) :=
  bundle_safe_bind _ _ sampleSafe (fun oneTime => bundle_safe_bind _ _
    (bundle_publication_safe setup index owner _ _ _ _) (fun published => bundle_after_safe index owner oneTime published))

/-- The actual complete owner-only Bundle program internally supplies its stronger administrative-query restriction. -/
theorem bundle_program_administrative (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    AllQueriesSatisfy ((Component.BeaconBundle.program (n := n) (E := E) (KemSK := KemSK) setup index).run owners)
      (bundleAdministrative (n := n) (E := E) (KemSK := KemSK)) := by
  unfold Component.BeaconBundle.program
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none =>
    exact bundle_safe_pure _ owners
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [phase]
      apply bundle_active_safe setup index owner _ _ owners
      exact bundle_safe_simulate (n := n) (source := source) (E := E) (KemSK := KemSK) (spec := unifSpec)
        (fun query => StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl (.inl query)))))
        (fun query => bundle_safe_lift _ ⟨rfl, fun _ => trivial⟩) PqxdhJointGapDh.sampleScalar
    | freshWithCoins scalar =>
      simp only [phase]
      exact bundle_active_safe setup index owner _ (bundle_safe_pure scalar) owners
    | initSent pending scalar | established completed | aborted control =>
      simp only [phase]
      exact bundle_safe_pure _ owners


variable (direction : Direction) (ordinal : Nat)

private theorem allowed_service_allowance
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (allowed : spec.Domain → Prop)
    (steps : ∀ query, allowed query → ∀ before result, result ∈ support ((implementation query).run before) →
      recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    have allowedHead := (allQueriesSatisfy_query_bind_iff _ _ _).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply (allowedHead.2 reply) middle result continued).trans (steps query allowedHead.1 before (reply, middle) queried)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual safe Bundle callback retains physical allowance; inactive phase advance and all original writer effects remain real. -/
theorem bundle_handler_allowance (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : bundleAdministrative (n := n) (E := E) (KemSK := KemSK) query)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with (query | query) | query
  · exact administrative_world_allowance direction ordinal query allowed before result supported
  · cases allowed
  · exact platform_work_allowance direction ordinal _ before result supported

/-- The original owner-only Bundle supplies its safe callback restriction internally and pays from the SAME entering physical allowance. -/
theorem bundle_program_allowance (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((Component.BeaconBundle.program setup index).run owners)).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world :=
  allowed_service_allowance direction ordinal _ (bundleAdministrative (n := n) (E := E) (KemSK := KemSK))
    (bundle_handler_allowance direction ordinal setup checks representation created selected pairs publicKey challenge writer)
    _ (bundle_program_administrative setup index owners) before result supported

/-- Complete actual Bundle commits returned owners over the actual reached Native without increasing sender allowance. -/
theorem bundle_allowance (index : Nat) (before : State n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact bundle_program_allowance direction ordinal setup checks representation created selected pairs publicKey challenge writer index
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) actual entered

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)
variable (world : CellService.World) (stop : Direction → Nat)

private theorem typed_bundle_allowance (index : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle index)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle index))).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer index)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact bundle_allowance direction ordinal cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer index before.2 actual entered

/-- Complete actual typed Bundle has zero selected sealing queries, retaining actual hashing, signing and writer effects. -/
theorem compiled_typed_bundle_selected_seal_zero (index : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle index))).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound
  change ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge cfg.writer index)).run before).IsQueryBoundP _ _
  simp only [Component.Commands.lift_observed_run, StateT.run_map, isQueryBoundP_map_iff]
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge cfg.writer .seal index before.2

/-- The SAME actual compiled typed Bundle cannot replenish the combined physical and lifetime allowance, without a caller invariant. -/
theorem compiled_typed_bundle_lifetime_payment (index : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle index)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle index))).run before))).run counter)) :
    lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := typed_bundle_allowance direction ordinal cfg rootIndex exposed index before result.1 actual
  have server := typed_query_server_remaining cfg rootIndex exposed direction (.inr (.bundle index)) before result.1 actual
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction (.inr (.bundle index)) before result.1 actual
  unfold lifetimeAllowance
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundleAdministrative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundleAdministrative

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundleAdministrative excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_administrative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_administrative

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_administrative includes [BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication.begin_interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_work_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_administrative, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_selected_seal_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_bundle_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining]
