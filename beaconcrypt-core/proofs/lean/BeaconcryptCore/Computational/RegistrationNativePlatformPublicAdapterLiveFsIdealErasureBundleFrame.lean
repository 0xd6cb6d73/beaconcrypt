-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBundleRun

/-! Actual Bundle callbacks preserve the physical initial-lineage classifier on the same supported reached state. The concrete program supplies the query restriction internally, so detached owner projection can use the actual reached Native without a caller frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Actual platform work retains the same physical table while its real platform state may change. -/
theorem bundle_platform_table {A : Type} (work : StateT P ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map] at supported
  obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
  cases equal
  rfl

/-- Actual public hashing keeps the physical table and all its initial-lineage flags. -/
theorem bundle_hash_table (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxDigest × State n source P KemSK)
    (supported : result ∈ support ((World.maskedQueries (.inr (.hash bytes))).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  simp only [World.maskedQueries, World.queries, worldWork, nativeWork, effects, effectKind,
    capability, publicHash, chargeKind, afterPublicHash, finishNative,
    StateT.run, bind_pure_comp, Functor.map_map] at supported
  obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
  cases equal
  rfl

/-- The actual charged advance keeps each physical initial-lineage flag, including every absent/refused branch. -/
theorem bundle_advance_lineage (owner : Nat) (phase : InactivePhase) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (supported : result ∈ support ((World.maskedQueries (.inr (.advanceOwner owner phase))).run before))
    (index : Nat) :
    physicalInitialLineage (n := n) result.2.1.1.server.world.world.owners index =
      physicalInitialLineage (n := n) before.1.1.server.world.world.owners index := by
  have mapped : Prod.map id (slotView .serverToBeacon 0) result ∈
      support ((erasedAdvanceWord (source := source) owner phase).run (slotView .serverToBeacon 0 before)) := by
    rw [← advance_word_view]
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  rw [erased_advance_data] at mapped
  have equal : Prod.map id (slotView .serverToBeacon 0) result =
      controlAdvanceData (source := source) owner phase (slotView .serverToBeacon 0 before) := by simpa using mapped
  have current := congrArg (fun actual : Bool × SlotViewType n source P KemSK =>
    physicalInitialLineage (n := n) actual.2.1.1.1.world.world.owners index) equal
  apply current.trans
  change physicalInitialLineage (n := n) (advanceRecord owner phase
    (chargeViewedSlotKind (source := source) .administrative (slotView .serverToBeacon 0 before)).1.1.1.world.world).2.owners index = _
  exact physical_lineage_advance _ owner phase index

/-- Every internally allowed original Bundle callback preserves its physical classifier on the same full result. -/
theorem bundle_callback_lineage {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK) query)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before))
    (index : Nat) :
    physicalInitialLineage (n := n) result.2.1.1.server.world.world.owners index =
      physicalInitialLineage (n := n) before.1.1.server.world.world.owners index := by
  cases query with
  | inr request => rw [bundle_platform_table (writer request) before result supported]
  | inl query => cases query with
    | inr kem => exact False.elim allowed
    | inl effect => cases effect with
      | inl coin => rw [finish_coin_table coin before result supported]
      | inr capability => cases capability with
        | hash bytes => rw [bundle_hash_table bytes before result supported]
        | advanceOwner owner phase => exact bundle_advance_lineage owner phase before result supported index
        | peerPresent _ => exact False.elim allowed
        | ownerPresent _ => exact False.elim allowed
        | appendOwner _ _ _ => exact False.elim allowed
        | installServer _ _ _ => exact False.elim allowed
        | installBeacon _ _ _ => exact False.elim allowed

/-- A locally allowed Bundle program transports the same classifier through the original reached-state binds. -/
theorem bundle_program_lineage {E I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (safe : work.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)))
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work).run before))
    (index : Nat) :
    physicalInitialLineage (n := n) result.2.1.1.server.world.world.owners index =
      physicalInitialLineage (n := n) before.1.1.server.world.world.owners index := by
  revert safe before result supported
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro _ before result supported
      simp only [simulateQ_pure, StateT.run_pure] at supported
      have equal : result = (value, before) := by simpa using supported
      cases equal
      rfl
  | query_bind query next ih =>
      intro safe before result supported
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
      obtain ⟨step, stepSupported, tailSupported⟩ := mem_support_bind_peel _ _ supported
      exact (ih step.1 (conditions.2 step.1) step.2 result tailSupported).trans
        (bundle_callback_lineage setup checks representation created selected pairs publicKey challenge writer query conditions.1 before step stepSupported index)

/-- The actual Bundle program internally preserves every detached owner classification at its same reached Native. -/
theorem actual_bundle_owner_views {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (direction : Direction) (position : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners)).run before)) :
    projectedOwners direction position result.2.1.1 result.1.2 =
      projectedOwners direction position before.1.1 result.1.2 := by
  have flags := bundle_program_lineage setup checks representation created selected pairs publicKey challenge writer
    ((BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners)
    (actual_bundle_program_queries setup index direction position before.1.1 owners) before result supported
  unfold projectedOwners
  apply congrArg (fun f => result.1.2.map f)
  funext current
  have erased : eraseCompletedFor direction position result.2.1.1 current =
      eraseCompletedFor direction position before.1.1 current := by
    change (if initialSite direction position then physicalInitialLineage (n := n)
      result.2.1.1.server.world.world.owners current.worldOwner else false) = _
    rw [flags]
    rfl
  simp only [beaconOwnerView, erased]

/-- Internal query restriction commutes with the literal result map, without changing any query or reply. -/
theorem restrict_bundle_map {E A B : Type} (f : A → B)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (safe : work.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK))) :
    restrictBundleWork (f <$> work) ((finish_queries_map_iff _ _ _).mpr safe) =
      f <$> restrictBundleWork work safe := by
  revert safe
  induction work using OracleComp.inductionOn with
  | pure value => intro _; rfl
  | query_bind query next ih =>
      intro safe
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [map_bind, restrictBundleWork, OracleComp.construct_query_bind]
      apply bind_congr
      intro reply
      exact ih reply (conditions.2 reply)

/-- Equal original free programs yield equal restricted programs with their respective internal proofs. -/
theorem restrict_bundle_congr {E A : Type}
    (first second : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (same : first = second)
    (firstSafe : first.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)))
    (secondSafe : second.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK))) :
    restrictBundleWork first firstSafe = restrictBundleWork second secondSafe := by
  cases same
  rfl

/-- The actual returned owners are projected with their SAME reached physical Native. -/
def projectBundleProgram (direction : Direction) (position : Nat)
    (actual : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK) :=
  ((actual.1.1, projectedOwners direction position actual.2.1.1 actual.1.2), slotView direction position actual.2)

/-- Interpret the complete kept original Bundle controller using exactly its internally reachable callbacks. -/
noncomputable def erasedBundleExecution {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (owners : List (OwnerViewType n source P)) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (Option (alloc.vec.Vec U8)) × List (OwnerViewType n source P)) :=
  simulateQ (erasedBundleRestricted (source := source) writer)
    (restrictBundleWork ((erasedBundleProgram (n := n) (source := source) (P := P) (E := E) setup index).run owners)
      (erased_bundle_program_queries setup index owners))

/-- The complete actual Bundle program factors through the entering kept owners and same full Word/P state internally. -/
theorem bundle_program_run_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (direction : Direction) (position : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK) :
    projectBundleProgram direction position <$>
      (simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
        ((BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners)).run before =
      (erasedBundleExecution setup writer index (projectedOwners direction position before.1.1 owners)).run
        (slotView direction position before) := by
  let work := (BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners
  let projection : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) →
      (RustM (Option (alloc.vec.Vec U8)) × List (OwnerViewType n source P)) :=
    Prod.map id (projectedOwners direction position before.1.1)
  have safe := actual_bundle_program_queries (E := E) setup index direction position before.1.1 owners
  have actual := bundle_restricted_program_view setup checks representation created selected pairs publicKey challenge writer
    direction position work safe before
  have mapped := congrArg (fun execution => Prod.map projection id <$> execution) actual
  have same : projectBundleProgram direction position <$>
      (simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work).run before =
      Prod.map projection (slotView direction position) <$>
        (simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work).run before := by
    simp only [map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro result supported
    have views := actual_bundle_owner_views setup checks representation created selected pairs publicKey challenge writer
      index direction position owners before result supported
    exact congrArg (fun kept : List (OwnerViewType n source P) =>
      (pure ((result.1.1, kept), slotView direction position result.2) : OracleComp ServiceSpec _)) views
  rw [same]
  have pairMap : (fun actual :
      (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK =>
      Prod.map projection id (Prod.map id (slotView direction position) actual)) =
      Prod.map projection (slotView direction position) := by
    funext result
    rfl
  simp only [Functor.map_map, pairMap] at mapped
  rw [mapped]
  have lifted : (simulateQ (erasedBundleRestricted (source := source) writer)
      (projection <$> restrictBundleWork work safe)).run (slotView direction position before) =
      Prod.map projection id <$> (simulateQ (erasedBundleRestricted (source := source) writer)
        (restrictBundleWork work safe)).run (slotView direction position before) := by
    rw [simulateQ_map, StateT.run_map]
    rfl
  rw [← lifted, ← restrict_bundle_map]
  change (simulateQ (erasedBundleRestricted (source := source) writer)
    (restrictBundleWork (projection <$> work) _)).run (slotView direction position before) = _
  have free := bundle_program_view (E := E) setup index direction position before.1.1 owners
  change projection <$> work = _ at free
  exact congrArg (fun restricted : OracleComp (BundleRestrictedSpec E n KemSK)
      (RustM (Option (alloc.vec.Vec U8)) × List (OwnerViewType n source P)) =>
      (simulateQ (erasedBundleRestricted (source := source) writer) restricted).run
        (slotView direction position before))
    (restrict_bundle_congr _ _ free _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_hash_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_hash_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_advance_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_advance_lineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_lineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_lineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_owner_views' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_owner_views
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrict_bundle_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrict_bundle_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrict_bundle_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrict_bundle_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectBundleProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectBundleProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleExecution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleExecution
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_run_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_run_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_run_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_owner_views,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrict_bundle_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_restricted_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_owner_views includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_lineage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_program_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_lineage includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_advance_lineage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_table,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_hash_table]
