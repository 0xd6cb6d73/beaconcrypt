-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordTyped
/-! The live view service dispatches actual low commands, pure public views, policy-checked reads and the private KEM provider. Its fixed byte comparison is exactly the promoted indexed expansion over the pinned root service, lowered through the promoted view interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec lower)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open PqxdhSecretInputKdf (RootOutput)
section Dispatch
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- The concrete opaque Word service answers exactly the four promoted view-interface classes. -/
noncomputable def wordH : QueryImpl (VSpec Handle (List (Option Handle)) source KemSK)
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .view => viewQueryH
  | .low parsed query => lowH cfg rootIndex parsed query
  | .read transcript request => readQueryH cfg.created cfg.credential target transcript request
  | .kem handle => kemQueryH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle

/-- The byte carrier retains the full original Word state and the promoted pinned-root cache. -/
abbrev StateB (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
    (n := n) (source := source) (P := P) (KemSK := KemSK) ×
    RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache

/-- The fixed byte comparison uses the original indexed Word compiler and promoted pinned-root oracle. -/
noncomputable def byteExpand (root : RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK))
      (StateT (StateB n source P KemSK) ProbComp) :=
  stack
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService cfg.setup cfg.checks
      (ambientB cfg) cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.selectedAccept)
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl rootIndex root)

/-- The promoted lowering keeps every Get, original low ordinal and pool-reveal route of the fixed byte side. -/
noncomputable def wordB (root : RootOutput) :
    QueryImpl (VSpec RatchetChain Obs source KemSK) (StateT (StateB n source P KemSK) ProbComp) :=
  fun query => simulateQ (byteExpand cfg rootIndex root)
    (lower cfg.created cfg.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop cfg.created cfg.credential target) query)

/-- The production interpretation realizes opaque handles in the promoted world of the fixed root. -/
noncomputable def interp (root : RootOutput) : Handle → RatchetChain :=
  CellService.realize cfg.setup.source (CellService.ofRoot cfg.setup.source root)

/-- The stop-zero world answers all cell requests in production and forwards the original uniform coins. -/
noncomputable def cells (root : RootOutput) : QueryImpl (CellService.Spec + unifSpec) ProbComp :=
  CellService.worldZero cfg.setup.source root

end Dispatch
#guard_full_output_values wordH includes [lowH, viewQueryH, readQueryH, kemQueryH]
#guard_full_output_values wordH excludes [renderNative, renderKernel, CellService.realize]
#guard_full_output_values wordB includes [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService,
  RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl, lower]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.byteExpand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.byteExpand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.interp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cells
