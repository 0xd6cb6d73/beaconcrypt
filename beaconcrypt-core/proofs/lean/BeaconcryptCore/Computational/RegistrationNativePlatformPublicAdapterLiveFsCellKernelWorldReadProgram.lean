-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads
/-! Actual live record reads through the same opaque cell-oracle interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld (World)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric (evaluate)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads (kernel)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind request)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

noncomputable def readClient (frontend : RegistrationNativePublicFrontend.State source) (before : World n)
    (owner : RecordOwner) (kind : Kind) : OracleComp (CellSpec + unifSpec) (Option (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))) :=
  simulateQ (fun query => ((CellSpec + unifSpec).query (.inl query) : OracleComp (CellSpec + unifSpec) _))
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit (source := source) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.reply kind (kernel frontend before owner)))

theorem read_source (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (start : RootOutput) (before : World n) (owner : RecordOwner) (kind : Kind) :
    simulateQ (evaluate crypto start) (readClient (KemSK := KemSK) frontend before owner kind) =
      pure (some (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
        (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
          { backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
            (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel crypto start []) before) }))) := by
  unfold readClient
  rw [← QueryImpl.simulateQ_compose]
  have same : evaluate crypto start ∘ₛ (fun query => ((CellSpec + unifSpec).query (.inl query) : OracleComp (CellSpec + unifSpec) _)) =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto start [] 0 := by
    funext query
    simp [QueryImpl.compose, evaluate]
  rw [same]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_production created credential privateRoots scalar frontend backend crypto start before owner kind

#guard_full_output_values readClient includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit, kernel]
#guard_full_output_values read_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_production]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram.readClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram.readClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadProgram.read_source
