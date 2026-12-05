-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram
/-! Protected opaque-chain reads are refused by the same cell service used for record execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld (World)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram (readClient)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads (kernel)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

noncomputable def evaluate (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (stop : Nat) : QueryImpl (CellSpec + unifSpec) ProbComp
  | .inl query => lineageImpl crypto start cells stop query
  | .inr coin => unifSpec.query coin

/-- The actual routed read is executed by the same selected lineage service, with no extra service request. -/
theorem read_eval (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (stop : Nat)
    (frontend : RegistrationNativePublicFrontend.State source) (before : World n) (owner : RecordOwner) (kind : Kind) :
    simulateQ (evaluate crypto start cells stop) (readClient (KemSK := KemSK) frontend before owner kind) =
      simulateQ (lineageImpl crypto start cells stop)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.reply kind (kernel frontend before owner))) := by
  unfold readClient
  rw [← QueryImpl.simulateQ_compose]
  have same : evaluate crypto start cells stop ∘ₛ (fun query => ((CellSpec + unifSpec).query (.inl query) : OracleComp (CellSpec + unifSpec) _)) =
      lineageImpl crypto start cells stop := by
    funext query
    simp [QueryImpl.compose, evaluate]
  rw [same]

/-- If the actual route reaches a protected lineage handle, the emitter refuses it without returning the chain bytes. -/
theorem protected_read (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (stop index : Nat)
    (frontend : RegistrationNativePublicFrontend.State source) (before : World n) (owner : RecordOwner) (kind : Kind)
    (chosen : RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.reply kind (kernel frontend before owner) =
      some (.chain (.lineage index))) (hidden : index < stop) :
    simulateQ (evaluate crypto start cells stop) (readClient (KemSK := KemSK) frontend before owner kind) = pure none := by
  rw [read_eval, chosen]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_stopped crypto start cells stop index hidden

#guard_full_output_values protected_read includes [read_eval, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_stopped]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.evaluate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.read_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.read_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.protected_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop.protected_read
