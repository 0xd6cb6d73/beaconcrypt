-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads

/-! Public owners, views and disclosure policy keep their original meaning. The actual directional slot cache answers ordinary values verbatim and withholds only a present hidden material. All source interpretation remains outside the executable read callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)

/-- The actual public-owner lookup keeps every missing owner, peer and inactive phase case. -/
noncomputable def kernel {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (before : Native n source P) :
    Option Kernel :=
  match owner with
  | .serverPeer identifier => before.server.world.world.server.bind fun server =>
      (server.records.server.peers identifier).map (·.kernel)
  | .beacon index => (before.beacons[index]?).bind fun beacon =>
      match before.server.world.world.owners[beacon.worldOwner]? with
      | some (.established _ current) => some current
      | _ => none

/-- Public-owner lookup commutes with the complete native source projection. -/
theorem kernel_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (before : Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kernelH owner (projectNative key cache before) =
      (kernel owner before).map (projectKernel key) := by
  cases owner with
  | serverPeer identifier =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kernelH, kernel,
        projectNative, projectEnvironment, projectRecord]
      cases found : before.server.world.world.server with
      | none => rfl
      | some current =>
          simp only [Option.map_some, Option.bind_some, RawCtxGenericRoleStorage.mapServer, Option.map_map]
          rfl
  | beacon index =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kernelH, kernel,
        projectNative, projectEnvironment, projectRecord, List.getElem?_map]
      cases found : before.beacons[index]? with
      | none => rfl
      | some beacon =>
          simp only [Option.bind_some]
          cases phase : before.server.world.world.owners[beacon.worldOwner]? with
          | none => rfl
          | some current => cases current <;> rfl

/-- The original public view reads only retained counters, roster and root handles. -/
noncomputable def view {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : Native n source P) : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Handle :=
  ⟨before.parsedAccepts,
    fun scope => (kernel
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) before).map
        (fun current => current.control.send_sequence.val),
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.beacons,
    fun handle => (before.server.sessions[handle]?).join.map fun ready => before.roots ready.reference⟩

/-- Material interpretation leaves the entire original public view unchanged. -/
theorem view_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewH (projectNative key cache before) = view before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewH, view, kernel_source, Option.map_map]
  rfl

/-- Optional KEM selection is the original live-owner lookup. -/
noncomputable def kemOf {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : Native n source P) (index : Nat) : Option Nat :=
  (before.beacons[index]?).bind fun owner =>
    if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner then some owner.kemHandle else none

/-- KEM selection preserves absent and inactive owner replies exactly. -/
theorem kem_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) (index : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemOfH (projectNative key cache before) index =
      kemOf before index := rfl

/-- The original policy runs before any cell or material disclosure. -/
noncomputable def policy {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (before : Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Bool
  | .beacon index .kem => decide (index = target.2.val) &&
      (before.beacons[index]?).any RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive
  | .tokenRoot handle | .tokenInput handle =>
      RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        transcript handle target.1.val && (before.server.sessions[handle]?).join.isSome
  | _ => false

/-- Policy depends on the same actual public source fields for every request. -/
theorem policy_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (before : Native n source P)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.policyH target transcript
      (projectNative key cache before) request = policy target transcript before request := by
  cases request <;> rfl

/-- The original Get boundary masks only the current uniform counter. -/
def maskRecord {n : Nat} (before : RecordState n) : RecordState n :=
  {before with primitive :=
    ((fun key cache => {before.primitive.1 key cache with uniform := 0}), before.primitive.2)}

/-- Current-native masking retains historical receipts, provider and platform state. -/
def maskNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : Native n source P) : Native n source P :=
  {before with server := {before.server with world :=
    {before.server.world with world := maskRecord before.server.world.world}}}

/-- The actual current mask commutes with full source restoration, without a zero-counter premise. -/
theorem mask_native_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) :
    projectNative key cache (maskNative before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH (projectNative key cache before) := rfl

/-- The original material reply preserves the literal absent-cache case. -/
def materialReply {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (value : core.option.Option RatchetMaterial) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK :=
  .value (match value with | .None => none | .Some material => some (.material material))

/-- Actual opaque cache emission reuses the frozen hidden-material withholding rule. -/
def emitSlot {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (value : core.option.Option RawCtxSelectedMessageKey.Slot) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK :=
  match RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit value with
  | none => .stopped
  | some reply => materialReply reply

/-- A stopped material reply means that the actual tagged lookup returned a hidden slot. -/
theorem emit_slot_stopped {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (value : core.option.Option RawCtxSelectedMessageKey.Slot) :
    (emitSlot value : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) = .stopped ↔
      ∃ nonce, value = .Some (.hidden nonce) := by
  cases value with
  | none => simp [emitSlot, RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit, materialReply]
  | some material => cases material <;>
      simp [emitSlot, RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit, materialReply]

/-- Every ordinary emitted reply equals the complete original source reply, including equal-key known aliases. -/
theorem emit_slot_source {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (key : CtxKey) (value : core.option.Option RawCtxSelectedMessageKey.Slot)
    (ordinary : (emitSlot value : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) ≠ .stopped) :
    (emitSlot value : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) =
      materialReply (RawCtxMaterialInterpretation.mapOption (RawCtxSelectedMessageKey.interpret key) value) := by
  cases value with
  | none => rfl
  | some material => cases material with
    | known material => rfl
    | hidden nonce => exact False.elim (ordinary rfl)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitSlot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_slot_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_slot_stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_slot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_slot_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitSlot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitSlot excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]
