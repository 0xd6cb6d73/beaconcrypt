-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Record reads return ordinary values or an explicit stop without passing lineage bytes through the client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle Kernel interpret nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

inductive Value where
  | chain (handle : Handle)
  | material (value : RatchetMaterial)

noncomputable def skipped (current : Kernel) (sequence : U64) : core.option.Option RatchetMaterial :=
  (refined_receive_key_total current sequence).choose

theorem skipped_exact (current : Kernel) (sequence : U64) : refined_receive_key current sequence = ok (skipped current sequence) :=
  (refined_receive_key_total current sequence).choose_spec

/-- The actual guarded skipped-material lookup reads no protected chain. -/
theorem skipped_source (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (current : Kernel) (sequence : U64) :
    RawCtxProtocolReveals.skippedKey (nativeKernel crypto start cells current) sequence = skipped current sequence := by
  have native := RawCtxProtocolReveals.skipped_exact (nativeKernel crypto start cells current) sequence
  change refined_receive_key (RawCtxChainInterpretation.mapChains (interpret crypto start cells) (interpret crypto start cells) current) sequence = _ at native
  rw [RawCtxChainInterpretation.receive_key_chains, skipped_exact] at native
  exact (RustM.ok.inj native).symm

noncomputable def reply : Kind → Option Kernel → Option Value
  | _, none => none
  | .sendChain, some current => some (.chain current.send_chain)
  | .receiveChain, some current => some (.chain current.receive_chain)
  | .skipped sequence, some current => match skipped current sequence with
      | .None => none
      | .Some material => some (.material material)

noncomputable def actual (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) : Option Value → Option (Secret source KemSK)
  | none => none
  | some (.chain handle) => some (.chain (interpret crypto start cells handle))
  | some (.material material) => some (.material material)

/-- A lineage read is decided by the world service and explicitly stops below its threshold. -/
noncomputable def emit : Option Value → OracleComp CellSpec (Option (Option (Secret source KemSK)))
  | none => pure (some none)
  | some (.chain (.known chain)) => pure (some (some (.chain chain)))
  | some (.chain (.lineage index)) => do
      let value ← CellSpec.query (.reveal index)
      match value with
      | .stopped => pure none
      | .value chain => pure (some (some (.chain (RawCtxFreshChainCut.concreteChain chain))))
  | some (.material material) => pure (some (some (.material material)))

/-- At world zero, every read returns exactly the interpreted source value, including absence. -/
theorem emit_production (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (value : Option Value) :
    simulateQ (lineageImpl crypto start [] 0) (emit (source := source) (KemSK := KemSK) value) =
      pure (some (actual crypto start [] value)) := by
  cases value with
  | none => rfl
  | some value => cases value with
    | material material => rfl
    | chain handle => cases handle with
      | known chain => rfl
      | lineage index => simp [emit, lineageImpl, actual, interpret]

/-- A protected lineage read below the stop threshold cannot return its bytes. -/
theorem emit_stopped (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (stop index : Nat) (hidden : index < stop) :
    simulateQ (lineageImpl crypto start cells stop)
      (emit (source := source) (KemSK := KemSK) (some (.chain (.lineage index)))) = pure none := by
  simp [emit, lineageImpl, hidden]

/-- A lineage read outside the stop threshold retains its exact world value. -/
theorem emit_visible (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (stop index : Nat) (visible : ¬ index < stop) :
    simulateQ (lineageImpl crypto start cells stop)
      (emit (source := source) (KemSK := KemSK) (some (.chain (.lineage index)))) =
      pure (some (some (.chain (interpret crypto start cells (.lineage index))))) := by
  simp [emit, lineageImpl, interpret, visible]

#guard_full_output_values skipped_source includes [RawCtxChainInterpretation.receive_key_chains, skipped_exact]
#guard_full_output_values emit_production includes [lineageImpl]
#guard_full_output_values emit_stopped includes [lineageImpl]
#guard_full_output_values emit_visible includes [lineageImpl]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.Value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.Value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_visible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_visible
