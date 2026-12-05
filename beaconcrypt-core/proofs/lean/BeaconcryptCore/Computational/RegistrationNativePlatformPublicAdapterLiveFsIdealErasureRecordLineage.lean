-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPhysicalServer
/-! Actual record key derivation preserves the receive-chain direction and known/lineage class used by the physical owner-view classifier. Every finite preparation and publication fact must be derived internally from the original computation; no caller stability certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual receive-chain classifier retains every server-to-beacon lineage index and distinguishes known handles. -/
def recordInitialChain : ChainH → Bool
  | (.serverToBeacon, .lineage _) => true
  | _ => false

/-- The existing physical classifier reads exactly the actual receive chain. -/
theorem record_initial_receive_lineage (kernel : Kernel) :
    initialReceiveLineage kernel = recordInitialChain kernel.receive_chain := by
  rfl

/-- The actual deterministic charged record derivation preserves the direction and known/lineage class at every lineage index. -/
theorem record_pure_step_initial_chain
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (chain : ChainH) :
    recordInitialChain (recordPureStep kdf world direction position chain).1 = recordInitialChain chain := by
  rcases chain with ⟨lineage, handle⟩
  cases lineage <;> cases handle <;> rfl


/-- The actual send driver updates its send chain only, retaining the receive-chain classifier for every KDF reply and context. -/
theorem record_send_ready_initial_chain {Context : Type}
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot Context) (reply : ChainH × Slot) :
    initialReceiveLineage (RawCtxChainSend.ready pending reply).advanced = initialReceiveLineage pending.entry := by
  rfl


/-- A successful generic outer RustM bind contains one actual successful intermediate and that same continuation result; it says nothing about an inner Rust Result constructor. -/
theorem record_rust_bind_success {A B : Type} (work : Aeneas.Std.RustM A)
    (follow : A → Aeneas.Std.RustM B) (value : B) (observed : (work >>= follow) = .ok value) :
    ∃ actual, work = .ok actual ∧ follow actual = .ok value := by
  cases work with
  | ok actual => exact ⟨actual, rfl, observed⟩
  | fail error => cases observed
  | div => cases observed

/-- The generic outer RustM pure-success bind keeps the exact supplied value; this local computational equation needs no imported optional simp name. -/
theorem record_rust_bind_ok {A B : Type} (value : A) (follow : A → Aeneas.Std.RustM B) :
    ((Aeneas.Std.RustM.ok value) >>= follow) = follow value := by
  rfl

/-- A local opening retains the entering receive-chain class and, for a future opening, the candidate final receive-chain class computed by the original finite preparation. -/
def RecordOpeningLineage {Context : Type}
    (pending : RawCtxInterpretedOpening.Opening ChainH ChainH Slot Context) (flag : Bool) : Prop :=
  initialReceiveLineage pending.entry = flag ∧
    match pending.prepared with
    | .PreparedReceiveCachedCase _ => True
    | .PreparedReceiveFutureCase future => recordInitialChain future.final_receive_chain = flag

/-- The finite receive preparation keeps its original entry class and the current request or pending future chain; this local invariant is discharged internally in actual endpoints. -/
def RecordEffectLineage {Context : Type}
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot Context) (flag : Bool) : Prop :=
  match effect with
  | .rejected entry _ => initialReceiveLineage entry = flag
  | .openRequested pending => RecordOpeningLineage pending flag
  | .kdfRequested pending => initialReceiveLineage pending.entry = flag ∧ recordInitialChain pending.request = flag

/-- One actual finite receive KDF step keeps the entry and current/final chain classes together; the KDF reply is the original internally computed deterministic step. -/
theorem record_resume_initial_chain {Context : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (pending : RawCtxChainReceive.Kdf ChainH ChainH Slot Context) (flag : Bool)
    (held : RecordEffectLineage (.kdfRequested pending) flag) :
    RecordEffectLineage
      (RawCtxChainReceive.normalResume pending (recordPureStep kdf world direction position pending.request)) flag := by
  have entryHeld := held.1
  have stepHeld := (record_pure_step_initial_chain kdf world direction position pending.request).trans held.2
  have observed := RawCtxChainReceive.normalResume_exact pending (recordPureStep kdf world direction position pending.request)
  unfold RawCtxChainReceive.resume at observed
  simp only [RawCtxChainReceive.rejected, record_rust_bind_ok] at observed
  repeat' (first
    | (simp only [Aeneas.Std.RustM.ok.injEq] at observed)
    | (rcases record_rust_bind_success _ _ _ observed with ⟨actual, workOk, observed⟩)
    | (split at observed))
  all_goals
    rw [← observed]
    first
    | exact entryHeld
    | exact ⟨entryHeld, stepHeld⟩


/-- The original entering finite receive plan derives its own entry/request classes from the actual kernel, including every refusal and cached branch. -/
theorem record_begin_initial_chain {Context : Type} (entry : Kernel) (target : Std.U64) (context : Context) :
    RecordEffectLineage (RawCtxChainReceive.normalBegin entry target context) (initialReceiveLineage entry) := by
  have requestHeld := (record_initial_receive_lineage entry).symm
  have observed := RawCtxChainReceive.normalBegin_exact entry target context
  unfold RawCtxChainReceive.beginReceive at observed
  simp only [RawCtxChainReceive.rejected] at observed
  repeat' (first
    | (simp only [Aeneas.Std.RustM.ok.injEq] at observed)
    | (rcases record_rust_bind_success _ _ _ observed with ⟨actual, workOk, observed⟩)
    | (split at observed))
  all_goals
    rw [← observed]
    first
    | rfl
    | exact ⟨rfl, True.intro⟩
    | exact ⟨rfl, requestHeld⟩

/-- The computed finite preparation yields either the original-entry class or the opening's internally tracked final-chain class. -/
def RecordStageLineage {Context : Type}
    (stage : Kernel ⊕ RawCtxInterpretedOpening.Opening ChainH ChainH Slot Context) (flag : Bool) : Prop :=
  match stage with
  | .inl entry => initialReceiveLineage entry = flag
  | .inr pending => RecordOpeningLineage pending flag


/-- The complete original finite preparation preserves the entry and reached opening classes jointly through its original rank recursion and actual charged KDF state updates. -/
theorem record_prepared_initial_chain
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) (flag : Bool) (held : RecordEffectLineage effect flag) :
    RecordStageLineage (recordPreparedState (source := source) kdf world direction position effect before).1 flag := by
  refine recordPreparedState.induct (source := source) kdf world direction position
    (motive := fun current state => ∀ flag, RecordEffectLineage current flag →
      RecordStageLineage (recordPreparedState (source := source) kdf world direction position current state).1 flag)
    ?_ ?_ ?_ effect before flag held
  · intro state entry context flag held
    simpa only [recordPreparedState, RecordStageLineage, RecordEffectLineage] using held
  · intro state pending flag held
    simpa only [recordPreparedState, RecordStageLineage, RecordEffectLineage] using held
  · intro state pending ih flag held
    simpa only [recordPreparedState] using
      ih flag (record_resume_initial_chain kdf world direction position pending flag held)

/-- The actual entering kernel supplies the finite-preparation class fact internally; the caller provides no lineage or source certificate. -/
theorem record_prepared_entry_initial_chain
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (entry : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) (before : SlotViewType n source P KemSK) :
    RecordStageLineage
      (recordPreparedState (source := source) kdf world direction position
        (RawCtxChainReceive.normalBegin entry target context) before).1 (initialReceiveLineage entry) := by
  exact record_prepared_initial_chain kdf world direction position _ before _
    (record_begin_initial_chain entry target context)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordInitialChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordInitialChain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_initial_receive_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_initial_receive_lineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_ready_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_ready_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_ok
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOpeningLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOpeningLineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordEffectLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordEffectLineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_resume_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_resume_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_begin_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_begin_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordStageLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordStageLineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_resume_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step_initial_chain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_ok]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_begin_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_initial_receive_lineage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_resume_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_initial_chain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_begin_initial_chain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
