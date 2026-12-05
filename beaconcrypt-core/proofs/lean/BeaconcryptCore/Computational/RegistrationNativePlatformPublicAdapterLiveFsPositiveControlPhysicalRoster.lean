-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconInstallation
/-! The physical World owner roster is distinct from the local Native Beacon list and both root/shared caches. Original source sampling and legacy Server resolution preserve this entire physical roster while retaining their real reached effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
variable {n : Nat}

/-- Actual counted World sampling changes its real primitive counters and retains the whole physical owner roster under any same interpreter. -/
theorem sampled_physical_roster {A : Type}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : ProbComp A) (before : WorldH n) (result : A × WorldH n)
    (supported : result ∈ support (simulateQ cells ((sampledH work).run before))) :
    result.2.owners = before.owners := by
  simp only [sampledH, StateT.run, simulateQ_bind] at supported
  obtain ⟨actual, _member, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  rw [simulateQ_pure] at continued
  have same := OracleComp.eq_of_mem_support_pure _ continued
  cases same
  rfl

/-- Legacy seed resolution retains the physical roster while preserving the exact actual seed cache and reached uniform counter. -/
theorem resolve_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (role : Role) (reference : KernelRef n) (before : WorldH n) (result : KernelH × WorldH n)
    (supported : result ∈ support (simulateQ cells ((resolveH role reference).run before))) :
    result.2.owners = before.owners := by
  cases reference with
  | known kernel =>
    simp only [resolveH, StateT.run_pure, simulateQ_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  | hidden slot =>
    simp only [resolveH, StateT.run, simulateQ_bind] at supported
    obtain ⟨actual, member, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
    rw [simulateQ_pure] at continued
    have same := OracleComp.eq_of_mem_support_pure _ continued
    cases same
    exact sampled_physical_roster cells _ before actual member

/-- Marking a real used legacy reference changes only its used coordinate, retaining the entire physical roster. -/
theorem mark_used_physical_roster (role : Role) (reference : KernelRef n) (before : WorldH n) :
    (markUsedH before role reference).owners = before.owners := by
  cases reference <;> rfl

/-- Actual Server installation preserves all physical Beacon owners through every refusal, legacy sample and reached Server-store update. -/
theorem server_install_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (keyId : U64) (binding : PeerBinding) (reference : KernelRef n)
    (before : WorldH n) (result : Bool × WorldH n)
    (supported : result ∈ support (simulateQ cells ((installServerRefH keyId binding reference).run before))) :
    result.2.owners = before.owners := by
  simp only [installServerRefH, StateT.run] at supported
  split at supported
  · rw [simulateQ_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  · split at supported
    · rw [simulateQ_bind] at supported
      obtain ⟨actual, member, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      rw [simulateQ_pure] at continued
      cases OracleComp.eq_of_mem_support_pure _ continued
      change (markUsedH actual.2 .server reference).owners = before.owners
      rw [mark_used_physical_roster]
      exact resolve_physical_roster cells .server reference before actual member
    · rw [simulateQ_pure] at supported
      cases OracleComp.eq_of_mem_support_pure _ supported
      rfl

/-- The local allowed-World predicate excludes exactly the three physical owner-writing operations. Concrete frontend bodies must discharge it internally. -/
def PhysicalRosterQuiet : (EnvEffects n).Domain → Prop
  | .inr (.appendOwner _ _ _) => False
  | .inr (.advanceOwner _ _) => False
  | .inr (.installBeacon _ _ _) => False
  | _ => True

/-- Every allowed actual World capability preserves the whole physical owner roster, while retaining real cache/seed/Server effects. -/
theorem capability_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (CapabilitySpec n).Domain) (before : WorldH n)
    (result : (CapabilitySpec n).Range query × WorldH n)
    (quiet : PhysicalRosterQuiet (.inr query))
    (supported : result ∈ support (simulateQ cells ((capabilityH query).run before))) :
    result.2.owners = before.owners := by
  cases query with
  | peerPresent key =>
    rw [show (capabilityH (.peerPresent key)).run before = pure (_, before) from rfl, simulateQ_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  | ownerPresent owner =>
    rw [show (capabilityH (.ownerPresent owner)).run before = pure (_, before) from rfl, simulateQ_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  | appendOwner _ _ _ | advanceOwner _ _ | installBeacon _ _ _ => exact False.elim quiet
  | installServer key binding reference => exact server_install_physical_roster cells key binding reference before result supported
  | hash bytes =>
    simp only [capabilityH, StateT.run, simulateQ_bind] at supported
    obtain ⟨actual, member, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
    rw [simulateQ_pure] at continued
    cases OracleComp.eq_of_mem_support_pure _ continued
    exact sampled_physical_roster cells _ before actual member

/-- The original pre-effect administrative/hash/coin charge preserves the same full physical roster for every allowed callback. -/
theorem effect_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (EnvEffects n).Domain) (before : WorldH n)
    (result : (EnvEffects n).Range query × WorldH n)
    (quiet : PhysicalRosterQuiet query)
    (supported : result ∈ support (simulateQ cells ((effectsH query).run before))) :
    result.2.owners = before.owners := by
  cases query with
  | inl coin =>
    exact sampled_physical_roster cells (unifSpec.query coin)
      (chargeKindH (effectKind (n := n) (.inl coin)) before) result supported
  | inr capability =>
    exact capability_physical_roster cells capability
      (chargeKindH (effectKind (.inr capability)) before) result quiet supported

variable {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The physical roster projection reads WorldH.owners from the complete actual H state, rather than the local Native Beacon list. -/
def physicalRosterH (before : StateH n source P KemSK) :
    List (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase KernelH) :=
  before.1.1.server.world.world.owners

/-- The actual current uniform mask leaves the entire physical roster unchanged. -/
theorem physical_roster_mask (before : StateH n source P KemSK) :
    physicalRosterH ((maskNativeH before.1.1, before.1.2), before.2) = physicalRosterH before := rfl

/-- Fresh local owner/environment rejoin keeps the physical roster reached by the actual body. -/
theorem physical_roster_rejoin (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : EnvH) (before : StateH n source P KemSK) :
    physicalRosterH (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH owners environment before) =
      physicalRosterH before := rfl

/-- The literal masked World callback retains the whole physical roster and all other actual reached coordinates when its concrete operation is allowed. -/
theorem finished_effect_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (EnvEffects n).Domain) (before : StateH n source P KemSK)
    (result : (EnvEffects n).Range query × StateH n source P KemSK)
    (quiet : PhysicalRosterQuiet query)
    (supported : result ∈ support (simulateQ cells ((finishNativeH (worldWorkH (effectsH query))).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [finishNativeH, worldWorkH, nativeWorkH, StateT.run, Functor.map_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact effect_physical_roster cells query before.1.1.server.world.world actual quiet member

/-- Original observation lifting keeps the same full result and physical roster; its local allowed-operation obligation stays explicit. -/
theorem observed_effect_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (EnvEffects n).Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : (EnvEffects n).Range query × (List (Option CellService.Handle) × StateH n source P KemSK))
    (quiet : PhysicalRosterQuiet query)
    (supported : result ∈ support (simulateQ cells
      ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, simulateQ_map] at supported
  obtain ⟨actual, member, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact finished_effect_physical_roster cells query before.2 actual quiet member

/-- Adaptive original World programs retain the complete physical roster when their all-reply syntax certificate excludes the owner-writing operations. The certificate remains a local interface for actual-body discharge. -/
theorem observed_world_program_physical_roster {A : Type}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : OracleComp (EnvEffects n) A) (quiet : work.AllQueriesSatisfy PhysicalRosterQuiet)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : A × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query)))) work).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
    exact supported.elim (fun middle fields =>
      (ih middle.1 (quiet.2 middle.1) middle.2 result fields.2).trans
        (observed_effect_physical_roster cells query before middle quiet.1 fields.1))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.resolve_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.resolve_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.mark_used_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.mark_used_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_install_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_install_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PhysicalRosterQuiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PhysicalRosterQuiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effect_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effect_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physicalRosterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physicalRosterH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_roster_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_roster_mask
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_roster_rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_roster_rejoin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_effect_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_effect_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_effect_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_effect_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_world_program_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_world_program_physical_roster
