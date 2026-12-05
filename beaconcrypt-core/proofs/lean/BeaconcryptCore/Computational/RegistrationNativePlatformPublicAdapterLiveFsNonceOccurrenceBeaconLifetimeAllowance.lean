-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBeaconEntryAtoms

/-! The actual saved-owner Beacon entry supplies selected-root origin internally on the same reached root map. Its real agreement/post continuation can increase physical sender allowance only for the selected saved handle. This local payment is joined with the pre-authentication terminal-owner credit, retaining all original failure, refusal and reached-state branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativeBeaconFrontend (Owner)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
variable (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The selected reached root belongs to the SAME actual saved owner, with root preservation supplied internally. -/
theorem observed_beacon_entry_selected_root_handle (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : RootStateInvariant rootIndex before.2)
    (word : RegistrationNativeSecretWord.Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (afterOwners : RegistrationNativeBeaconFrontend.State source) (afterEnv : Env)
    (after : List (Option CellService.Handle) × State n source P KemSK)
    (supported : (((RustM.ok (.completed word (.beacon ready)), afterOwners), afterEnv), after) ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before))
    (chosen : after.2.1.1.roots ready.reference = .root) : owner.kemHandle = selected := by
  have reached := beacon_root_state_program rootIndex _
    (finish_driver_root_state_invariant setup selected pairs publicKey challenge exposed owner scalar rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    owners environment before held (((RustM.ok (.completed word (.beacon ready)), afterOwners), afterEnv), after) supported
  exact observed_beacon_reference_atom_handle setup selected pairs publicKey challenge exposed owner scalar rootIndex
    authenticated owners environment before word ready afterOwners afterEnv after supported (reached.1 ready.reference chosen)

/-- Actual post credit can be positive only for that selected saved handle; ordinary-owner completion receives zero. -/
theorem observed_beacon_entry_post_credit (direction : Direction)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : RootStateInvariant rootIndex before.2)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before)) :
    beaconPostCredit direction (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1.1.1) result.2.2 ≤
      (if owner.kemHandle = selected then beaconDirectionCredit direction else 0) := by
  classical
  by_cases same : owner.kemHandle = selected
  · simpa only [ite_eq_left same] using beacon_post_credit_le direction
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1.1.1) result.2.2
  · rw [ite_eq_right same]
    cases outcomeEq : result.1.1.1 with
    | fail error => rfl
    | div => rfl
    | ok outcome => cases outcome with
      | native frame => rfl
      | completed word completed => cases completed with
        | rejected previous => rfl
        | server ready => rfl
        | beacon ready =>
          have ordinary : result.2.2.1.1.roots ready.reference ≠ .root := by
            intro chosen
            exact same (observed_beacon_entry_selected_root_handle setup selected pairs publicKey challenge exposed owner scalar
              rootIndex authenticated owners environment before held word ready result.1.1.2 result.1.2 result.2
              (by simpa only [← outcomeEq] using supported) chosen)
          change birthRoleCredit direction true (result.2.2.1.1.roots ready.reference) ≤ 0
          cases root : result.2.2.1.1.roots ready.reference with
          | root => exact False.elim (ordinary root)
          | lineage lineage index => rfl
          | known key => rfl

private theorem lifetime_agreement_actual_run (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)) =
      (do let outcome ← simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
          Component.BeaconFinish.post setup.source index owner
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome) :
        Component.InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes))) := by
  let actual : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec
      (Component.InitialOpening.BeaconM n source P KemSK) := fun query => match query with
    | .inl query => Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex query
    | .inr ready => Component.BeaconFinish.post setup.source index owner ready
  have callbacks :
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar) = actual := by
    funext query
    dsimp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]
    erw [simulateQ_spec_query]
    cases query <;> rfl
  rw [← QueryImpl.simulateQ_compose, callbacks]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
    simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query]
  have driverCallbacks :
      (actual ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift) =
      Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex := by
    funext query
    simp [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift, actual]
  rw [← QueryImpl.simulateQ_compose, driverCallbacks]

/-- Actual agreement and post/install are funded only by the SAME selected saved owner, never one credit for each call. -/
theorem finish_agreement_owner_allowance (direction : Direction) (ordinal rootIndex index : Nat)
    (packet : Option registration.ResponsePacket) (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : RootStateInvariant rootIndex before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run owners).run environment).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world +
        (if owner.kemHandle = selected then beaconDirectionCredit direction else 0) := by
  rw [lifetime_agreement_actual_run] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, entered, continued⟩ := supported
  have frame := finish_driver_program_physical_frame setup selected pairs publicKey challenge exposed owner scalar rootIndex
    _ owners environment before actual entered
  have same := record_allowance_frame direction ordinal before.2.1.1.server.world.world actual.2.2.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have paid := finish_post_allowance setup.source direction ordinal index owner _ actual.1.1.2 actual.1.2 actual.2 result continued
  have credit := observed_beacon_entry_post_credit setup selected pairs publicKey challenge exposed direction owner scalar rootIndex
    authenticated owners environment before held actual entered
  rw [same] at paid
  exact paid.trans (Nat.add_le_add_left credit _)

private theorem choice_authenticated_owner {index : Nat} (owner saved : Owner source) (scalar savedScalar : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareChoice index owner scalar reply owners environment before))
    (successful : result.1.1.1 = .authenticated saved savedScalar authenticated) : owner = saved := by
  change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar reply).run owners).run environment).run before) at supported
  cases reply with
  | fail error =>
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    cases successful
  | div =>
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    cases successful
  | ok reply => cases reply with
    | Err previous =>
      cases previous <;>
      · simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, _, rfl⟩ := supported
        cases successful
    | Ok value =>
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      cases successful
      rfl

private theorem active_authenticated_owner (index : Nat) (owner saved : Owner source)
    (scalar savedScalar : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet owners environment before))
    (successful : result.1.1.1 = .authenticated saved savedScalar authenticated) : owner = saved := by
  change result ∈ support ((((Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, _, continued⟩ := supported
  exact choice_authenticated_owner owner saved scalar savedScalar actual.1.1.1 authenticated
    actual.1.1.2 actual.1.2 actual.2 result continued successful

private theorem pure_not_authenticated (value : RustM (Option Pqxdh.Bytes))
    (saved : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure (.finished value) : Component.InitialOpening.BeaconM n source P KemSK (Prepared source)) owners environment before))
    (successful : result.1.1.1 = .authenticated saved scalar authenticated) : False := by
  change result ∈ support ((((pure (.finished value) : Component.InitialOpening.BeaconM n source P KemSK (Prepared source)).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  cases successful

/-- Actual selected-owner authenticated preparation spends the ONE entering pending-owner credit before any agreement callback. -/
theorem finish_prepare_authenticated_birth_credit (index poolLength : Nat) (packet : Option registration.ResponsePacket)
    (saved : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (handles : OwnerHandles owners poolLength)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before))
    (successful : result.1.1.1 = .authenticated saved scalar authenticated) (chosen : saved.kemHandle = selected) :
    beaconOwnerCredit selected owners = 1 ∧ beaconOwnerCredit selected result.1.1.2 = 0 := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact False.elim (pure_not_authenticated _ saved scalar authenticated owners environment before result supported successful)
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins coins | established completed | aborted control =>
      simp only [found, phase] at supported
      exact False.elim (pure_not_authenticated _ saved scalar authenticated owners environment before result supported successful)
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact False.elim (pure_not_authenticated _ saved scalar authenticated owners environment before result supported successful)
      | div =>
        simp only [found, phase, aborted] at supported
        exact False.elim (pure_not_authenticated _ saved scalar authenticated owners environment before result supported successful)
      | ok control =>
        simp only [found, phase, aborted] at supported
        have same := active_authenticated_owner setup index owner saved oneTime scalar pending control packet authenticated
          owners environment before result supported successful
        have handle : owner.kemHandle = selected := congrArg Owner.kemHandle same |>.trans chosen
        exact ⟨beacon_owner_credit_pending selected owners poolLength index handles owner found handle (by simp [phase, phaseRank]),
          prepare_active_beacon_credit_spent setup selected index owner oneTime pending control packet owners environment before
            found handle result supported (by rw [successful]; intro same; cases same)⟩

private theorem finish_credit_program {K A : Type} {spec : OracleSpec K}
    (implementation : QueryImpl spec (Component.InitialOpening.BeaconM n source P KemSK))
    (steps : ∀ query owners environment before result,
      result ∈ support ((((implementation query).run owners).run environment).run before) →
      beaconOwnerCredit selected result.1.1.2 ≤ beaconOwnerCredit selected owners)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    beaconOwnerCredit selected result.1.1.2 ≤ beaconOwnerCredit selected owners := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, entered, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (steps query owners environment before actual entered)

/-- The complete actual Finish body transfers physical allowance against ONE shared selected-handle lifetime credit. -/
theorem finish_body_shared_birth_payment (direction : Direction) (ordinal rootIndex index poolLength : Nat)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2) (handles : OwnerHandles owners poolLength)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected result.1.1.2 ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected owners := by
  classical
  have wholeMono := beacon_owner_credit_advance selected owners result.1.1.2
    (finish_body_forward setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before result supported)
  change result ∈ support ((((Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.body, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, entered, continued⟩ := supported
  have preparedAllowance := finish_prepare_allowance direction ordinal setup index packet owners environment before actual entered
  cases prepared : actual.1.1.1 with
  | finished reply =>
    simp only [prepared, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact Nat.add_le_add preparedAllowance (Nat.mul_le_mul_left _ wholeMono)
  | authenticated owner scalar authenticated =>
    simp only [prepared] at continued
    have reachedRoot := finish_prepare_root_state_invariant rootIndex setup index packet owners environment before held actual entered
    have agreementAllowance := finish_agreement_owner_allowance setup selected pairs publicKey challenge exposed direction ordinal
      rootIndex index packet owner scalar authenticated actual.1.1.2 actual.1.2 actual.2 reachedRoot result continued
    by_cases chosen : owner.kemHandle = selected
    · have spent := finish_prepare_authenticated_birth_credit setup selected index poolLength packet owner scalar authenticated
        owners environment before handles actual entered prepared chosen
      have laterMono := finish_credit_program selected
        (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
        (fun query oldOwners oldEnv oldBefore reached queried => beacon_owner_credit_advance selected oldOwners reached.1.1.2
          (finish_handler_forward setup selected pairs publicKey challenge exposed rootIndex index packet query oldOwners oldEnv oldBefore reached queried))
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))
        actual.1.1.2 actual.1.2 actual.2 result continued
      have afterSpent : beaconOwnerCredit selected result.1.1.2 = 0 := by omega
      rw [ite_eq_left chosen] at agreementAllowance
      rw [afterSpent, spent.1, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      omega
    · rw [ite_eq_right chosen, Nat.add_zero] at agreementAllowance
      exact Nat.add_le_add (agreementAllowance.trans preparedAllowance) (Nat.mul_le_mul_left _ wholeMono)

/-- Actual observed Finish rejoins the SAME returned owners and reached physical tables under the shared credit payment. -/
theorem finish_observed_shared_birth_payment (direction : Direction) (ordinal rootIndex index poolLength : Nat)
    (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2) (handles : OwnerHandles before.2.1.1.beacons poolLength)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected result.2.2.1.1.beacons ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected before.2.1.1.beacons := by
  rw [Component.BeaconFinish.observed_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  have paid := finish_body_shared_birth_payment setup selected pairs publicKey challenge exposed direction ordinal rootIndex index poolLength packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) held handles actual entered
  have frame := finish_rejoin_physical_frame actual.1.1.2 actual.1.2 actual.2.2
  have same := record_allowance_frame direction ordinal actual.2.2.1.1.server.world.world
    (Component.BeaconFinish.rejoin actual.1.1.2 actual.1.2 actual.2.2).1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  change recordAllowance direction ordinal (Component.BeaconFinish.rejoin actual.1.1.2 actual.1.2 actual.2.2).1.1.server.world.world +
      beaconDirectionCredit direction * beaconOwnerCredit selected actual.1.1.2 ≤ _
  rw [same]
  exact paid

/-- The complete public Finish retains its full actual reply/observations and shared Beacon lifetime payment. -/
theorem finish_shared_birth_payment (direction : Direction) (ordinal rootIndex index poolLength : Nat)
    (packet : Option registration.ResponsePacket) (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before) (handles : OwnerHandles before.1.1.beacons poolLength)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected result.2.1.1.beacons ≤
      recordAllowance direction ordinal before.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected before.1.1.beacons := by
  rw [Component.BeaconFinish.finish_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact finish_observed_shared_birth_payment setup selected pairs publicKey challenge exposed direction ordinal rootIndex index poolLength packet
    ([], before) held handles actual entered

variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Whole-result compilation keeps the same actual credit inequality and the full reached Word and counter. -/
theorem compiled_finish_shared_birth_payment (rootIndex index poolLength : Nat)
    (packet : Option registration.ResponsePacket) (before : State n source P KemSK) (counter : Nat)
    (held : RootStateInvariant rootIndex before) (handles : OwnerHandles before.1.1.beacons poolLength)
    (result : ((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected result.1.2.1.1.beacons ≤
      recordAllowance direction ordinal before.1.1.server.world.world +
        beaconDirectionCredit direction * beaconOwnerCredit selected before.1.1.beacons :=
  finish_shared_birth_payment setup selected pairs publicKey challenge exposed direction ordinal rootIndex index poolLength packet
    before held handles result.1 (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- The SAME actual compiled Finish jointly makes zero selected seals and spends only its one shared Beacon lifetime credit. -/
theorem compiled_finish_shared_payment (rootIndex index poolLength : Nat)
    (packet : Option registration.ResponsePacket) (before : State n source P KemSK) (counter : Nat)
    (held : RootStateInvariant rootIndex before) (handles : OwnerHandles before.1.1.beacons poolLength)
    (result : ((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter)) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 ∧
      recordAllowance direction ordinal result.1.2.1.1.server.world.world +
          beaconDirectionCredit direction * beaconOwnerCredit selected result.1.2.1.1.beacons ≤
        recordAllowance direction ordinal before.1.1.server.world.world +
          beaconDirectionCredit direction * beaconOwnerCredit selected before.1.1.beacons :=
  ⟨compiled_finish_selected_seal_zero kdf world stop direction ordinal setup selected pairs publicKey challenge exposed
      rootIndex index packet before counter,
    compiled_finish_shared_birth_payment setup selected pairs publicKey challenge exposed kdf world stop direction ordinal
      rootIndex index poolLength packet before counter held handles result supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_selected_root_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_selected_root_handle

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_selected_root_handle includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_reference_atom_handle, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_root_state_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_post_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_post_credit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_post_credit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_selected_root_handle]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_owner_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_owner_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_owner_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_beacon_entry_post_credit, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authenticated_birth_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authenticated_birth_credit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authenticated_birth_credit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_pending, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_active_beacon_credit_spent]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_shared_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_shared_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_shared_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authenticated_birth_credit, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_owner_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_shared_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_shared_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_shared_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_shared_birth_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejoin_physical_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_shared_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_shared_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_shared_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_shared_birth_payment]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_shared_birth_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_shared_birth_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_selected_seal_zero]
