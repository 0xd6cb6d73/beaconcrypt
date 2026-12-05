-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconStoreDriver
/-! Actual rejection, opening and application-copy/install continuations retain the entire optional opaque Server store, composing only SAME full callback supports and reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem rejected_store_run (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((beaconRejectedH owner reply).run owners).run environment).run before) =
      (fun actual => (((reply, owners), environment), actual.2)) <$>
        ((liftObservedH (finishNativeH (worldWorkH (effectsH (.inr (.advanceOwner owner.worldOwner .aborted)))))).run before) := by
  have sourceRun :
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected
        (n := n) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment) =
      (fun (_ : Bool) => ((reply, owners), environment)) <$>
        (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
          (.inl (.inr (.advanceOwner owner.worldOwner .aborted)))) :
          OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Bool) := by rfl
  have allowed :
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected
        (n := n) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment).AllQueriesSatisfy
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld :=
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply owners environment
  change (simulateQ
    (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected
        (n := n) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment)
      allowed)).run before = _
  simp only [sourceRun]
  change ((simulateQ
    (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    ((fun (_ : Bool) => ((reply, owners), environment)) <$>
      (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query
        (.inr (.advanceOwner owner.worldOwner .aborted))) :
        OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Bool))).run before) = _
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

/-- Actual abort retains the full Server store while keeping the real physical owner-abort effect and literal original reply. -/
theorem beacon_rejected_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconRejectedH owner reply).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rw [rejected_store_run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => serverStoreH point.2.2) same).trans
    (observed_noninstall_server_store cells (.inr (.advanceOwner owner.worldOwner .aborted))
      True.intro before actual called)

/-- The complete original copy/install/phase-or-abort computation retains the whole Server store on every outcome. -/
theorem beacon_install_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconInstallH index owner completed).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error | div =>
    simp only [beaconInstallH, copied, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | ok application =>
    simp only [beaconInstallH, copied, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, rest⟩ := supported
    have earlier := beacon_install_base_server_store cells owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      owners environment before actual called
    cases installed : actual.1.1.1 with
    | false =>
      simp only [installed, Bool.false_eq_true, ↓reduceIte] at rest
      exact (beacon_rejected_server_store cells owner (.ok none : RustM (Option Pqxdh.Bytes))
        actual.1.1.2 actual.1.2 actual.2 result rest).trans earlier
    | true =>
      simp only [installed, ↓reduceIte, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at rest
      obtain ⟨published, phaseSupport, finalSupport⟩ := rest
      have phaseStore := beacon_phase_server_store cells index
        (.established ⟨completed.control, completed.binding, completed.application⟩)
        actual.1.1.2 actual.1.2 actual.2 published phaseSupport
      simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at finalSupport
      cases finalSupport
      exact phaseStore.trans earlier

private def OpeningStoreFrame {Value : Type} (cells : QueryImpl CellSpec ProbComp)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) : Prop :=
  ∀ owners environment before result,
    result ∈ support (simulateQ cells ((((work.run owners).run environment).run before))) →
      serverStoreH result.2.2 = serverStoreH before.2

private theorem storeFrame_pure {Value : Type} (cells : QueryImpl CellSpec ProbComp) (value : Value) :
    OpeningStoreFrame cells (pure value : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

private theorem storeFrame_bind {Value Next : Type} (cells : QueryImpl CellSpec ProbComp)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) Next)
    (firstFrame : OpeningStoreFrame cells work) (nextFrame : ∀ value, OpeningStoreFrame cells (next value)) :
    OpeningStoreFrame cells (work >>= next) := by
  intro owners environment before result supported
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  exact (nextFrame actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result rest).trans
    (firstFrame owners environment before actual first)

private theorem storeFrame_reference (cells : QueryImpl CellSpec ProbComp) (reference : RegistrationNativeSecretWord.Key) :
    OpeningStoreFrame cells (beaconBaseH (liftObservedH (referenceHandleH reference)) :
      BM (n := n) (source := source) (P := P) (KemSK := KemSK) CellService.Handle) := by
  intro owners environment before result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_run,
    simulateQ_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

private theorem storeFrame_cell {Value : Type} (cells : QueryImpl CellSpec ProbComp) (work : OracleComp CellSpec Value) :
    OpeningStoreFrame cells (beaconBaseH (liftObservedH (StateT.lift work)) :
      BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_cell_lift_run, simulateQ_map] at supported
  obtain ⟨value, _called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  cases same
  rfl

private theorem storeFrame_record {I : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Request) :
    OpeningStoreFrame cells (beaconRecordsH setup wire query : BM (n := n) (source := source) (P := P) (KemSK := KemSK) _) := by
  intro owners environment before result supported
  exact beacon_record_server_store cells setup wire query owners environment before result supported

private theorem storeFrame_records {I Value : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    OpeningStoreFrame cells (simulateQ (beaconRecordsH setup wire) work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  exact beacon_record_program_server_store cells setup wire work owners environment before result supported

private theorem storeFrame_continue {Value : Type} (cells : QueryImpl CellSpec ProbComp) (action : RustM Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, OpeningStoreFrame cells (next value)) : OpeningStoreFrame cells (continueOpenH action next) := by
  cases action with
  | fail error | div => exact storeFrame_pure cells _
  | ok value => exact framed value

private theorem storeFrame_continue_result {Value : Type} (cells : QueryImpl CellSpec ProbComp)
    (action : RustM (core.result.Result Value pqxdh.BeaconAborted))
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, OpeningStoreFrame cells (next value)) : OpeningStoreFrame cells (continueOpenResultH action next) := by
  cases action with
  | fail error | div => exact storeFrame_pure cells _
  | ok result => cases result with
    | Err aborted => exact storeFrame_pure cells _
    | Ok value => exact framed value

/-- The actual root-reference/cell/one-step/commitment opening stage retains the entire Server store with its full same-state callback effects. -/
theorem opening_cell_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (committed : registration.BeaconRecordCommitment)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((openingCellH setup wire ready committed).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  have framed : OpeningStoreFrame cells (openingCellH (n := n) (source := source) (P := P) setup wire ready committed) := by
    unfold openingCellH
    apply storeFrame_bind cells _ _ (storeFrame_reference cells _)
    intro handle
    cases initialChainsH setup.source handle with
    | none => exact storeFrame_pure cells _
    | some pair =>
      rcases pair with ⟨first, second⟩
      apply storeFrame_bind cells _ _ (storeFrame_cell cells _)
      intro born
      cases born with
      | none => exact storeFrame_pure cells _
      | some pair =>
        rcases pair with ⟨kernel, material⟩
        apply storeFrame_continue cells
        intro advanced
        apply storeFrame_continue cells
        intro transcript
        exact storeFrame_records cells setup wire _
  exact framed owners environment before result supported

/-- The actual ratchet-KDF opening stage retains the whole Server store, including every original request/resume failure branch. -/
theorem opening_kdf_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (pending : registration.BeaconRecordKdf)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((openingKdfH setup wire ready pending).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  have framed : OpeningStoreFrame cells (openingKdfH (n := n) (source := source) (P := P) setup wire ready pending) := by
    unfold openingKdfH
    apply storeFrame_continue cells
    intro request
    apply storeFrame_bind cells _ _ (storeFrame_record cells setup wire _)
    intro reply
    apply storeFrame_continue_result cells
    intro phase
    cases phase with
    | KdfRequested later | AeadRequested later => exact storeFrame_pure cells _
    | CommitmentRequested committed => exact opening_cell_server_store cells setup wire ready committed
  exact framed owners environment before result supported

/-- The complete original initial opening retains the whole optional Server store while keeping all actual KDF/hash/AEAD/header effects and both local layers. -/
theorem opening_initial_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((openingInitialH setup wire ready).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  have framed : OpeningStoreFrame cells (openingInitialH (n := n) (source := source) (P := P) setup wire ready) := by
    unfold openingInitialH
    apply storeFrame_continue cells
    intro initial
    apply storeFrame_continue cells
    intro request
    apply storeFrame_bind cells _ _ (storeFrame_record cells setup wire _)
    intro reply
    apply storeFrame_continue_result cells
    intro phase
    cases phase with
    | CommitmentRequested committed | AeadRequested later => exact storeFrame_pure cells _
    | KdfRequested pending => exact opening_kdf_server_store cells setup wire ready pending
  exact framed owners environment before result supported

/-- Every original post-agreement continuation retains the whole Server store through the SAME opening/install or actual abort result. -/
theorem beacon_post_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconPostH setup wire index owner ready).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases ready with
  | fail error | div => exact beacon_rejected_server_store cells owner _ owners environment before result supported
  | ok optional => cases optional with
    | none => exact beacon_rejected_server_store cells owner _ owners environment before result supported
    | some value =>
      simp only [beaconPostH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
      obtain ⟨opened, called, rest⟩ := supported
      have earlier := opening_initial_server_store cells setup wire value owners environment before opened called
      cases outcome : opened.1.1.1 with
      | fail error | div =>
        simp only [outcome] at rest
        exact (beacon_rejected_server_store cells owner _ opened.1.1.2 opened.1.2 opened.2 result rest).trans earlier
      | ok answer => cases answer with
        | Err aborted =>
          simp only [outcome] at rest
          exact (beacon_rejected_server_store cells owner _ opened.1.1.2 opened.1.2 opened.2 result rest).trans earlier
        | Ok completed =>
          simp only [outcome] at rest
          exact (beacon_install_server_store cells index owner completed opened.1.1.2 opened.1.2 opened.2 result rest).trans earlier

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_rejected_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_rejected_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_cell_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_cell_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_kdf_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_kdf_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_initial_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_initial_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_server_store
