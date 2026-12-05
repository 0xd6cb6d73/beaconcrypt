-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage
import BeaconcryptCore.Computational.RawCtxFreshChainCut
/-! Opaque lineage handles for the kernel-parametric live controllers. The interpreter is a proof-side function and is not passed to the handle client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec chainAt)
open RawCtxChainInterpretation (mapChains)

/-- A client-known native chain or an opaque coordinate of the protected lineage. -/
inductive Handle where
  | known : RatchetChain → Handle
  | lineage : Nat → Handle

/-- World-side interpretation of a handle, including arbitrary eager hybrid cells. -/
noncomputable def interpret (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) : Handle → RatchetChain
  | .known chain => chain
  | .lineage index => RawCtxFreshChainCut.concreteChain (chainAt source start cells index)

abbrev Kernel := RefinedRatchet Handle Handle RatchetMaterial

noncomputable def nativeKernel (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (entry : Kernel) : ConcreteRatchetKernel :=
  ⟨mapChains (interpret source start cells) (interpret source start cells) entry⟩

/-- Rebase arbitrary native state without claiming its coordinates are protected. -/
def rebase (entry : ConcreteRatchetKernel) : Kernel :=
  mapChains Handle.known Handle.known entry.refined

/-- A native kernel is recovered exactly, including counters and all receive slots. -/
theorem native_rebase (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (entry : ConcreteRatchetKernel) :
    nativeKernel source start cells (rebase entry) = entry := by
  simp only [nativeKernel, rebase, mapChains, interpret]

/-- Replacing one known coordinate by its actual lineage handle preserves the interpreted bytes. -/
theorem lineage_matches (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (index : Nat) :
    interpret source start cells (.lineage index) = RawCtxFreshChainCut.concreteChain (chainAt source start cells index) := rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.rebase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.native_rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.native_rebase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.lineage_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.lineage_matches
