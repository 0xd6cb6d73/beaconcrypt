-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
import BeaconcryptCore.Computational.RawCtxProtocolReveals
/-! Actual skipped-key reads of the handle/material kernel preserve missing and mistagged slots. An unavailable material read is stopped only when its actual source key is disclosed and the original byte gate becomes false. Known-value aliases remain ordinary replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RawCtxSelectedMessageKey (Slot interpret)
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel)
open RawCtxMaterialInterpretation

noncomputable def skipped (entry : Kernel) (sequence : Std.U64) : core.option.Option Slot :=
  (refined_receive_key_total entry sequence).choose

/-- The opaque read uses the same total extracted tagged cache lookup. -/
theorem skipped_exact (entry : Kernel) (sequence : Std.U64) :
    refined_receive_key entry sequence = .ok (skipped entry sequence) :=
  (refined_receive_key_total entry sequence).choose_spec

/-- Interpreting both private chain handles and material gives the exact native skipped-key read for every cache state. -/
theorem skipped_native (source : FixedHkdfSha512NoSaltSource) (start key : RootOutput) (cells : List FullOutput)
    (entry : Kernel) (sequence : Std.U64) :
    RawCtxProtocolReveals.skippedKey
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source start cells (mapRefined (interpret key) entry)) sequence =
      mapOption (interpret key) (skipped entry sequence) := by
  have native := RawCtxProtocolReveals.skipped_exact
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source start cells (mapRefined (interpret key) entry)) sequence
  change refined_receive_key (RawCtxChainInterpretation.mapChains
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.interpret source start cells)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.interpret source start cells)
    (mapRefined (interpret key) entry)) sequence = _ at native
  rw [RawCtxChainInterpretation.receive_key_chains, receive_key_map, skipped_exact, rust_map_ok] at native
  exact (RustM.ok.inj native).symm

/-- Known cache contents are emitted exactly; the unavailable selected key stops before it can become an API reply. -/
def emit : core.option.Option Slot → Option (core.option.Option RatchetMaterial)
  | .None => some .None
  | .Some (.known material) => some (.Some material)
  | .Some (.hidden _) => none

/-- Emission preserves the literal source optional value and includes all known-key aliases. -/
theorem emit_exact (key : RootOutput) (value : core.option.Option Slot) (reply : core.option.Option RatchetMaterial)
    (emitted : emit value = some reply) : mapOption (interpret key) value = reply := by
  cases value with
  | none => exact Option.some.inj emitted
  | some material => cases material with
    | hidden nonce => contradiction
    | known material => exact Option.some.inj emitted

/-- A stopped read is precisely an actual successful lookup of an unavailable material slot. -/
theorem stopped_iff (value : core.option.Option Slot) :
    emit value = none ↔ ∃ nonce, value = .Some (.hidden nonce) := by
  cases value with
  | none => simp [emit]
  | some material => cases material <;> simp [emit]

/-- Withholding a selected skipped key is justified by the existing byte freshness gate after that same actual source disclosure. -/
theorem hidden_not_fresh {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (key : RootOutput) (nonce : NonceOutput) (blocked prior : List RatchetChain)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History mlSource KemSK)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (blockedKey : RawCtxFreshChainCut.concreteChain key ∈ blocked) :
    ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh blocked prior
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.note request (some (.material (interpret key (.hidden nonce)))) history) := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.material_alias_not_fresh
  exact blockedKey

#guard_full_output_values skipped_native includes [RawCtxProtocolReveals.skipped_exact, RawCtxChainInterpretation.receive_key_chains, receive_key_map, skipped_exact]
#guard_full_output_values hidden_not_fresh includes [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.material_alias_not_fresh]
#guard_full_output_values emit excludes [RawCtxSelectedMessageKey.interpret]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.skipped_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.emit_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.stopped_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.stopped_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.hidden_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReads.hidden_not_fresh
