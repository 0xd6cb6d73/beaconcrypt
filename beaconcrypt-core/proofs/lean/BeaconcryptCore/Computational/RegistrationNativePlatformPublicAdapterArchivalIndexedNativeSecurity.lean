-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized
/-! The current configured native and actual initialized source archival observations reach the concrete indexed uniform-root client. Every reduction and resource origin is constructed from the same source program; no whole-run source or security relation is assumed. This is a root-distribution comparison, not final record-event fairness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity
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

noncomputable def ordinary (initial : RegistrationNativeExperiment.Initial n KemSK source) :=
  RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration initial.created initial.credential

noncomputable def uniformObservation (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ProbComp Bool :=
  PqxdhCorrelatedExpandHybrid.uniformGame
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client setup checks (ordinary configuration initial)
      bounds mode first after budget previous past initial selectedAccept selected)

noncomputable def rootLoss (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ℝ :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.loss setup checks (ordinary configuration initial)
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac) bounds mode first after budget previous book past initial selectedAccept selected +
  PqxdhCorrelatedExtractFamily.advantage setup.hmac
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks (ordinary configuration initial)
      bounds mode first after budget previous past initial selectedAccept selected) +
  ∑ index ∈ Finset.range (budget.accept + budget.finish),
    (PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac
      (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client setup checks (ordinary configuration initial)
          bounds mode first after budget previous past initial selectedAccept selected) index)).boolDistance
      (PqxdhSecretInputKdf.hmacPrfRandomGame
        (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client setup checks (ordinary configuration initial)
            bounds mode first after budget previous past initial selectedAccept selected) index))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete actual configured native first/capture/normalized-reveal/post observation has the indexed ordinary KEM, correlated Extract and A+F Expand comparison, from supported actual generated startup. -/
theorem native_uniform_bound (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public) ((initial.state, previous), past)).boolDistance
      (uniformObservation configuration bounds mode first after budget previous past initial selectedAccept selected) ≤
        rootLoss configuration bounds mode first after budget previous book past initial selectedAccept selected := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalRootKemSource.compiled configuration initial.created initial.credential correct
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
    (after initial.public) ((initial.state, previous), past) book]
  rw [RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity.model_real configuration bounds mode first after previous book past
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac) ensureInit identityIndex serverKeyId initial started]
  exact RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.source_uniform_bound setup checks
    (ordinary configuration initial) bounds mode first after budget previous book past functional correct initial bounded selectedAccept selected

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
local notation "Packet" => {value // value ∈ support
  (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng)}

/-- An actual supported initialized source Store, internally represented by its constructor receipt, reaches the same indexed uniform-root observation and explicit primitive loss without a caller startup or whole-run equation. -/
theorem ready_source_uniform_bound (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first ready.initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalKemExecution.sourceGame configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first ready.initial)
      (after ready.initial.public)
      (RegistrationNativePlatformPublicAdapterArchivalInitialized.publicState configuration objects ensureInit serverEd previous identityIndex identifier rng packet ready returned) []).boolDistance
      (uniformObservation configuration bounds mode first after budget previous [] ready.initial selectedAccept selected) ≤
        rootLoss configuration bounds mode first after budget previous book [] ready.initial selectedAccept selected := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.source_compiled configuration ready.initial.created ready.initial.credential correct
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first ready.initial)
    (after ready.initial.public) _ [] book]
  change (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation configuration ready.initial.created ready.initial.credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first ready.initial)
    (after ready.initial.public) ((ready.initial.state, previous), []) book).boolDistance _ ≤ _
  have emptyPool := (RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup configuration.generator configuration.view
    previous identityIndex identifier rng packet.val ready packet.property returned).2.1
  have model : RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation configuration ready.initial.created ready.initial.credential
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first ready.initial)
      (after ready.initial.public) ((ready.initial.state, previous), []) book =
      RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks (ordinary configuration ready.initial)
        (PqxdhJointDhExtractFamily.actualExtract setup.hmac) bounds mode first after previous book [] ready.initial := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.observation,
      RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real,
      RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.program,
      RegistrationNativePlatformPublicAdapterArchivalRootKemSource.implementation,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project,
      RegistrationNativePlatformPublicAdapterArchivalKemNative.project, emptyPool, ordinary]
  rw [model]
  exact RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.source_uniform_bound setup checks
    (ordinary configuration ready.initial) bounds mode first after budget previous book [] functional correct ready.initial bounded selectedAccept selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.native_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.native_uniform_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.ready_source_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.ready_source_uniform_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity
