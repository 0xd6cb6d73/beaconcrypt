-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordKind
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending

/-! The literal fixed-template initializer retains all public continuation fields and every Rust failure, divergence or source refusal. Only the actual advanced kernel and consumed material are represented by opaque directional slots; their private projection is the original pending capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RawCtxSelectedMessageKey (Slot interpret)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (Result)

private def public64 : pqxdh.concrete.InitialRatchetKdfResponse :=
  RawCtxSelectedInitialConstructor.response64
    ((List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput) ++ (List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput))

private def public76 : RatchetKdfResponse :=
  RawCtxKdfRequestTable.fullResponse (List.Vector.replicate 76 0)

/-- The executable initializer keeps the actual source branches, public fields and opaque born payload. -/
def initialPending (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × Slot) : RustM (Result (Pending Kernel)) := do
  let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) public64 public76
  match result with
  | .Err control => pure (.Err control)
  | .Ok pending => do
      let kernel ← born.1
      pure (.Ok ⟨pending.state, kernel, pending.pending.seal.context,
        pending.pending.seal.logical, pending.pending.seal.sequence, born.2⟩)

/-- The source-only projection restores both opaque payloads without modifying any public continuation field. -/
def projectPending (key : PqxdhSecretInputKdf.RootOutput) (value : Pending Kernel) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH :=
  ⟨value.state, projectKernel key value.kernel, value.context, value.logical, value.sequence,
    interpret key value.material⟩

/-- Every original failure, divergence, refusal or successful pending capability is restored exactly. -/
theorem initial_pending_source (key : PqxdhSecretInputKdf.RootOutput)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (born : RustM Kernel × Slot) :
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPending key)
      (initialPending initial born) =
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialPendingH initial
      (projectKernel key <$> born.1, interpret key born.2) := by
  unfold initialPending RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialPendingH
  change _ = ((do
    let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) public64 public76
    match result with
    | .Err control => pure (.Err control)
    | .Ok pending => do
      let kernel ← projectKernel key <$> born.1
      pure (.Ok { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project
        (fun _ => kernel) pending with material := interpret key born.2 })) : RustM (Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)))
  cases prepared : RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) public64 public76 with
  | fail error | div => rfl
  | ok outcome => cases outcome with
    | Err previous => rfl
    | Ok pending =>
      rcases born with ⟨kernel, material⟩
      cases kernel <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialPending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initial_pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initial_pending_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialPending includes [
  BeaconcryptCore.Computational.RegistrationSeedErasure.selected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialPending excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
