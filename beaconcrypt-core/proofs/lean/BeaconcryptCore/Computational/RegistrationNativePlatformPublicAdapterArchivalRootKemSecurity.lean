-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection
import BeaconcryptCore.Computational.RegistrationNativeKemInitializedSource
/-! Actual generated startup discharges the root-aware private KEM initialization seam. The current-source archival observation has the selected ordinary KEM comparison while retaining its complete prefix Book in the hybrid. No whole-run simulation or secrecy premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)


open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev Client (n : Nat) (source : RegistrationNativeMldsa.Source) := RegistrationNativeKemServerState.State n source


abbrev ServiceSpec := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)



open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) (past : Archive)
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual supported generated initialization supplies exactly the empty private pool of the executable root-aware ordinary KEM client. -/
theorem model_real (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation configuration initial.created initial.credential extractImpl
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public) ((initial.state, previous), past) book =
    RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential)
      extractImpl bounds mode first after previous book past initial := by
  have emptyPool := RegistrationNativeKemInitializedSource.start_pool setup source ensureInit identityIndex serverKeyId initial started
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation,
    RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real,
    RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.program,
    RegistrationNativePlatformPublicAdapterArchivalRootKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project,
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project, emptyPool]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same actual initialized root-aware observation has its ordinary KEM hop in either real or R1 interpretation, with all-reply public bills derived internally. -/
theorem source_close (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) (index : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation configuration initial.created initial.credential extractImpl
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public) ((initial.state, previous), past) book).boolDistance
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.hybrid setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential)
        extractImpl bounds mode first after budget previous book past initial selected index) ≤
    RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.loss setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential)
      extractImpl bounds mode first after budget previous book past initial selected index := by
  rw [model_real configuration bounds mode first after previous book past extractImpl ensureInit identityIndex serverKeyId initial started]
  exact RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.source_close setup checks _ extractImpl bounds mode first after
    budget previous book past functional initial bounded selected index

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The exact complete actual current native archival observation has the root-aware ordinary KEM hop, preserving the same source root contract and primitive assumptions. -/
theorem native_close (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) (index : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public) ((initial.state, previous), past)).boolDistance
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.hybrid setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential)
        (PqxdhJointDhExtractFamily.actualExtract setup.hmac) bounds mode first after budget previous book past initial selected index) ≤
    RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.loss setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential)
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac) bounds mode first after budget previous book past initial selected index := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalRootKemSource.compiled configuration initial.created initial.credential correct
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
    (after initial.public) ((initial.state, previous), past) book]
  exact source_close configuration bounds mode first after budget previous book past _ functional ensureInit identityIndex serverKeyId
    initial started bounded selected index

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.model_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.model_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.source_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.source_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.native_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.native_close
