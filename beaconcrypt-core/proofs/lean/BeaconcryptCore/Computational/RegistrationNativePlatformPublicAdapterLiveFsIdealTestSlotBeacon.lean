-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers

/-! The actual Beacon agreement retains detached routes and installed kernels, including its root observation. Local (n := n) (source := source) (P := P) (KemSK := KemSK) phase updates preserve each public worldOwner, and the final reached-state rejoin transports exactly those indices. These local laws keep all original preparation, authentication and refusal outcomes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers (Retains retains_refl retains_trans)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A B : Type} {base : OracleSpec I}

/-- Public physical-owner routes ignore local frontend phase changes. -/
def OwnerIndices (owners : RegistrationNativeBeaconFrontend.State source) : List Nat := owners.map (·.worldOwner)

private def Local (work : Component.InitialOpening.BeaconM n source P KemSK A) : Prop :=
  ∀ owners environment before result,
    result ∈ support (((work.run owners).run environment).run before) →
      Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners

private theorem local_bind (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (next : A → Component.InitialOpening.BeaconM n source P KemSK B)
    (body : Local (n := n) (source := source) (P := P) (KemSK := KemSK) work) (tail : ∀ value, Local (n := n) (source := source) (P := P) (KemSK := KemSK) (next value)) : Local (n := n) (source := source) (P := P) (KemSK := KemSK) (work >>= next) := by
  intro owners environment before result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  have first := body owners environment before middle called
  have last := tail middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued
  exact ⟨retains_trans _ _ _ last.1 first.1, last.2.trans first.2⟩

private theorem base_local
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (body : ∀ before result, result ∈ support (work.run before) → Retains result.2.2.1.1 before.2.1.1) :
    Local (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.beaconBase work) := by
  intro owners environment before result reached
  simp only [Component.BeaconFinish.beaconBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨body before actual called, rfl⟩

private theorem journal_local (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    Local (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.agreementJournal (n := n) (source := source) (P := P) (KemSK := KemSK) query) := by
  intro owners environment before result reached
  change result ∈ support (pure ((((), owners),
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), before) :
      OracleComp ServiceSpec _) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨retains_refl _, rfl⟩

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- Every actual Beacon driver callback retains public route indices and all previously live native kernels. -/
theorem driver_fields (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex query).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  have actual : Local (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query) := by
    rcases query with query | query
    · exact base_local _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program setup.hmac rootIndex query)
    · apply local_bind _ _ (journal_local query)
      intro _
      apply base_local
      intro state actual ran
      change actual ∈ support ((fun after => (after.1, (state.1, after.2))) <$>
        ((simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run state.2)) at ran
      rw [support_map] at ran
      obtain ⟨called, supported, rfl⟩ := ran
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.program_retains _ _
        (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.beacon_kernel setup selected pairs publicKey challenge exposed owner oneTime)
        state.2 called supported
  exact actual owners environment before result reached

private theorem driver_program (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A) :
    Local (n := n) (source := source) (P := P) (KemSK := KemSK) (simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work) := by
  intro owners environment before result reached
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨retains_refl _, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have first := driver_fields setup selected pairs publicKey challenge exposed owner oneTime rootIndex query
        owners environment before middle called
      have last := ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued
      exact ⟨retains_trans _ _ _ last.1 first.1, last.2.trans first.2⟩

/-- The actual complete Beacon agreement supplies every callback preservation fact internally. -/
theorem agreement_fields (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex authenticated).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners :=
  driver_program setup selected pairs publicKey challenge exposed owner oneTime rootIndex
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) owners environment before result reached

private theorem set_indices (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (current : RegistrationNativeBeaconFrontend.Owner source) (phase : RegistrationNativeBeaconFrontend.Phase)
    (selected : owners[index]? = some current) : OwnerIndices (owners.set index {current with phase}) = OwnerIndices owners := by
  induction owners generalizing index with
  | nil => cases selected
  | cons head tail ih =>
      cases index with
      | zero =>
          cases Option.some.inj selected
          rfl
      | succ index =>
          change head.worldOwner :: OwnerIndices (tail.set index {current with phase}) = head.worldOwner :: OwnerIndices tail
          rw [ih index selected]

/-- Every original local frontend phase update preserves the public physical-owner routes and actual lower native kernels. -/
theorem phase_fields (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Unit × RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.phaseBase index phase).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  change result ∈ support (pure ((((), match owners[index]? with
    | none => owners | some current => owners.set index {current with phase}), environment), before)) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  refine ⟨retains_refl _, ?_⟩
  cases selected : owners[index]? with
  | none => rfl
  | some current => exact set_indices owners index current phase selected

/-- Actual response authentication retains each local public route and all installed native kernels for every verification outcome. -/
theorem authentication_fields (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationAuthenticationExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.authentication setup query).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  cases query with
  | hash request =>
      simp only [Component.BeaconFinish.authentication, StateT.run, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash
        (RegistrationInputs.hashBytes request) before.2 actual called, rfl⟩
  | mldsa request =>
      change result ∈ support (pure (((_, owners), environment), before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨retains_refl _, rfl⟩
  | ed25519 request =>
      change result ∈ support (pure (((_, owners), environment), before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨retains_refl _, rfl⟩

/-- The actual rejection callback preserves public routes and every established kernel even when it advances an inactive owner. -/
theorem rejected_fields (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.rejectedBase owner reply).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner owner.worldOwner .aborted before.2 actual called, rfl⟩

/-- Replacing local frontend phases at identical physical-owner indices changes no public native kernel getter. -/
theorem kernel_indices (before : Native n source P) (owners : RegistrationNativeBeaconFrontend.State source)
    (same : OwnerIndices owners = OwnerIndices before.beacons)
    (recordOwner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) :
    kernel recordOwner {before with beacons := owners} = kernel recordOwner before := by
  cases recordOwner with
  | serverPeer identifier => rfl
  | beacon index =>
      have lookup := congrArg (fun list => list[index]?) same
      simp only [OwnerIndices, List.getElem?_map] at lookup
      cases selected : owners[index]? with
      | none =>
          cases original : before.beacons[index]? with
          | none => simp only [kernel, selected, original, Option.bind_none]
          | some current => simp only [selected, original, Option.map_none, Option.map_some] at lookup; cases lookup
      | some current =>
          cases original : before.beacons[index]? with
          | none => simp only [selected, original, Option.map_none, Option.map_some] at lookup; cases lookup
          | some prior =>
              simp only [selected, original, Option.map_some] at lookup
              have indexSame := Option.some.inj lookup
              simp only [kernel, selected, original, Option.bind_some]
              rw [indexSame]

/-- The original final reached-state rejoin preserves all old live kernels when its internally computed local owner indices are retained. -/
theorem rejoin_existing (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : State n source P KemSK) (same : OwnerIndices owners = OwnerIndices before.1.1.beacons) :
    ExistingKernels (Component.BeaconFinish.rejoin owners environment before).1.1 before.1.1 := by
  intro recordOwner current present
  refine ⟨current, ?_, fun _ aligned => aligned⟩
  change kernel recordOwner {before.1.1 with beacons := owners} = some current
  rw [kernel_indices before.1.1 owners same recordOwner]
  exact present

/-- The actual initial opening retains its same detached owner routes and all installed native kernels for every parse/open outcome. -/
theorem initial_fields (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted) × RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.InitialOpening.initialOpening kdf ready).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_stable
    kdf ready owners environment before result reached
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_same _ _ fields.1,
    congrArg OwnerIndices fields.2.2⟩

/-- The actual guarded typed install retains all older kernels and leaves the detached frontend route list unchanged. -/
theorem install_fields (physicalOwner : Nat) (shell : BeaconShell) (current : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.beaconInstallBase physicalOwner shell current).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  simp only [Component.BeaconFinish.beaconInstallBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have oldKernels := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_existing
    physicalOwner shell current before.2 actual called
  refine ⟨⟨?_, oldKernels⟩, rfl⟩
  dsimp only [Component.BeaconFinish.beaconInstallWord, StateT.run] at called
  simp only [support_pure, Set.mem_singleton_iff] at called
  cases called
  rfl

/-- The same reached-state owner-index equality transports the complete existing client root association through final publication. -/
theorem rejoin_coherent
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) (before : State n source P KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before.1.1)
    (same : OwnerIndices owners = OwnerIndices before.1.1.beacons) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client (Component.BeaconFinish.rejoin owners environment before).1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 _ held (rejoin_existing owners environment before same)

/-- Equal internally computed public route lists retain the same optional physical owner at every index. -/
theorem route_at (left right : RegistrationNativeBeaconFrontend.State source)
    (same : OwnerIndices left = OwnerIndices right) (index : Nat) :
    (left[index]?).map (·.worldOwner) = (right[index]?).map (·.worldOwner) := by
  have lookup := congrArg (fun list => list[index]?) same
  simpa only [OwnerIndices, List.getElem?_map] using lookup

/-- One actual agreement result supplies its route/kernel preservation and returned-reference observation identity jointly. -/
theorem agreement_root_fields (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex authenticated).run owners).run environment).run before)) :
    (Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners) ∧
      ∀ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1.1.1 = ok (some ready) →
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.ReferenceObserved ready result.2 :=
  ⟨agreement_fields setup selected pairs publicKey challenge exposed owner oneTime rootIndex authenticated owners environment before result reached,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.agreement_reference setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex authenticated owners environment before result reached⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.OwnerIndices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.OwnerIndices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.driver_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.driver_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.phase_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.phase_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.authentication_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.authentication_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejected_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejected_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.kernel_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.kernel_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.initial_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.initial_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.install_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.install_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_coherent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.route_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.route_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_root_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_root_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.driver_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.driver_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.phase_fields includes [
  List.rec]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.authentication_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejected_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.kernel_indices]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.initial_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_stable]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.install_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_coherent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_root_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.agreement_reference]
