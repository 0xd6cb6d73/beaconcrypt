-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps
import BeaconcryptCore.Computational.RegistrationNativeKemSelectedSource
import BeaconcryptCore.Computational.RegistrationNativeKemTotalSource
import BeaconcryptCore.Computational.RegistrationNativeKemInitializedSource
/-! The actual current archival two-phase observation has a selected ordinary one-key KEM comparison with coefficient-one IND-CCA and correctness losses. Exact source-derived creation/no-secret-reveal bounds and actual generated startup discharge the private reservation premises. This is the KEM hop, not the later secret-input/KDF/record secrecy telescope. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity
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


abbrev ServiceSpec := RegistrationNativePlatformPublicAdapterArchivalKemSource.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Auxiliary := Client n source × P
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (past : Archive)

noncomputable def firstProgram (initial : RegistrationNativeExperiment.Initial n KemSK source) :=
  RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public)

noncomputable def program (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    OracleComp (ServiceSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  RegistrationNativePlatformPublicAdapterArchivalKemExecution.client (setup := setup) (checks := checks) initial.created
    (RegistrationNativeKemServerState.project initial.state) past (firstProgram (setup := setup) bounds mode first initial) (after initial.public)

noncomputable def other (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E)
      (StateT (Auxiliary (n := n) (source := source) (P := P)) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation initial.created initial.credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

noncomputable def real (initial : RegistrationNativeExperiment.Initial n KemSK source) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential
    (firstProgram (setup := setup) bounds mode first initial) (after initial.public) ((initial.state, previous), past)

noncomputable def adversary (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : PqxdhKemIndCca.OneKeyAdversary setup.kem :=
  RegistrationNativeKemTotalGame.adversary setup.baseImpl setup.kem (other configuration initial)
    (pure (RegistrationNativeKemServerState.project initial.state, previous))
    (program (setup := setup) (checks := checks) bounds mode first after past initial) budget.create selected index

noncomputable def hybrid (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : ProbComp Bool :=
  RegistrationNativeKemTotalGame.branch setup.baseImpl setup.kem (other configuration initial)
    (pure (RegistrationNativeKemServerState.project initial.state, previous))
    (program (setup := setup) (checks := checks) bounds mode first after past initial) budget.create selected index false

noncomputable def loss (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : ℝ :=
  (setup.kem.IND_CCA_Advantage (PqxdhInitializerSecrecy.runtimeOfImpl (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl))
    (adversary configuration bounds mode first after budget previous past initial selected index).toINDCCA).toReal +
      RegistrationNativeKemTotalCorrectness.correctnessError setup.baseImpl setup.kem

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- The actual admitted public program derives both ordinary private-KEM reservation bills for its complete archival continuation. -/
theorem public_bills (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public)) :
    (program (E := E) (setup := setup) (checks := checks) bounds mode first after past initial).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK)) budget.create ∧
    (program (E := E) (setup := setup) (checks := checks) bounds mode first after past initial).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK)) 0 := by
  have bills := RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_client_bills
    (n := n) (source := source) (E := E) setup checks initial.created
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public) budget bounded
    (RegistrationNativeKemServerState.project initial.state) past (after initial.public)
  constructor
  · apply (isQueryBoundP_congr_pred (p := RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate .create)
      (p' := (RegistrationNativeKemReservation.IsCreate (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK))) ?_).mp bills.1
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  · apply (isQueryBoundP_congr_pred (p := RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate .reveal)
      (p' := (RegistrationNativeKemPoolSource.IsReveal (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK))) ?_).mp bills.2
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemPoolSource.IsReveal]
    · rfl

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual generated startup and admitted public caps give the entire archival observation its selected-first ordinary KEM distribution. -/
theorem initialized_source (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) :
    EvalDistEq (real configuration bounds mode first after previous past initial)
      (RegistrationNativeKemTotalSource.source setup.baseImpl setup.kem (other configuration initial)
        (pure (RegistrationNativeKemServerState.project initial.state, previous))
        (program (setup := setup) (checks := checks) bounds mode first after past initial) budget.create selected) := by
  have emptyPool := RegistrationNativeKemInitializedSource.start_pool setup source ensureInit identityIndex serverKeyId initial started
  have bills := public_bills (E := E) (setup := setup) (checks := checks) bounds mode first after budget past initial bounded
  have selectedLaw := (RegistrationNativeKemSelectedSource.selected_source setup.baseImpl setup.kem
    (other configuration initial) (program (setup := setup) (checks := checks) bounds mode first after past initial)
    budget.create selected (bills.1.mono (Nat.le_succ _)) bills.2
    (RegistrationNativeKemServerState.project initial.state, previous)).map (fun result => result.1.getD false)
  rw [real, RegistrationNativePlatformPublicAdapterArchivalKemExecution.compiled]
  simpa only [RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation, program,
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project, emptyPool, other,
    RegistrationNativeKemTotalSource.source, Functor.map_map, Function.comp_def, Option.getD_some,
    map_bind, pure_bind, RegistrationNativeKemPoolSource.project, Prod.map, id_eq, bind_pure_comp] using selectedLaw

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete current archival source observation has its ordinary selected KEM hop with coefficient-one IND-CCA and correctness losses. -/
theorem source_close (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) (index : Nat) :
    (real configuration bounds mode first after previous past initial).boolDistance
      (hybrid configuration bounds mode first after budget previous past initial selected index) ≤
        loss configuration bounds mode first after budget previous past initial selected index := by
  have original := initialized_source configuration bounds mode first after budget previous past ensureInit identityIndex serverKeyId
    initial started bounded selected
  have reconstruction := RegistrationNativeKemTotalSource.source_real setup.baseImpl setup.kem
    (other configuration initial) (pure (RegistrationNativeKemServerState.project initial.state, previous))
    (program (setup := setup) (checks := checks) bounds mode first after past initial) budget.create selected index
  have same := original.trans reconstruction.symm
  have eventEq := same.prEvent_eq (fun result => result = true)
  have bound := RegistrationNativeKemTotalCorrectness.source_close setup.baseImpl setup.kem functional
    (other configuration initial) (pure (RegistrationNativeKemServerState.project initial.state, previous))
    (program (setup := setup) (checks := checks) bounds mode first after past initial) budget.create selected index
  simpa only [hybrid, loss, adversary, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, eventEq] using bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.public_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.public_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.initialized_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.initialized_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.source_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSecurity.source_close
