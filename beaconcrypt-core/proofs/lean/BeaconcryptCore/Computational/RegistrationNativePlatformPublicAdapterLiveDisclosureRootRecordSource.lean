-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! The original ordinary record mode/ledger/read interface has a derived full source computation on the actual same root/test-instrumented run. Finish plaintext remains visible exactly as before. Initial source objects and the original runtime profile are reached through literal cold construction; erasure changes only private analysis instrumentation, not commands, observations or primitive/platform effects. This operational transport is not a cryptographic FS bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec eraseTrace)

noncomputable def physical (before : State (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration created credential
    (eraseTrace configuration created credential before.2)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Every complete ordinary multi-test record/read client is the literal original source computation and original mode projection, including its complete ledger and physical poststate. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed ((result.1, result.2.1), physical configuration created credential result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
        configuration created credential correct serverKid bounds mode) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created))
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler setup.source.crypto
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
            serverKid bounds mode) work).run before.1)) (physical configuration created credential before) := by
  have erased := congrArg (Functor.map (fun result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Legacy (n := n) configuration created credential =>
      embed ((result.1, result.2.1), RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration created credential result.2.2)))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.program_erase configuration created credential correct serverKid bounds mode work before)
  have associated := congrArg (Functor.map (fun result :
      (A × RegistrationNativeLedger.State) × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential =>
      embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration created credential result.2)))
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds mode) work before.1 (eraseTrace configuration created credential before.2))
  simp only [Functor.map_map, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.original,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase, physical] at erased associated ⊢
  exact erased.trans (associated.symm.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.program
    configuration created credential _ (eraseTrace configuration created credential before.2)))

/-- From the original empty ledger, this is exactly the existing canonical modeProfile's full ledger/read program; no initial-payload challenge or additional projection is inserted. -/
theorem canonical (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential) :
    (fun result => embed ((result.1, result.2.1), physical configuration created credential result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
        configuration created credential correct serverKid bounds mode) work).run (RegistrationNativeLedger.empty, before) =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created))
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program setup.source.crypto
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
            serverKid bounds mode work)) (physical configuration created credential (RegistrationNativeLedger.empty, before)) :=
  program configuration created credential correct serverKid bounds mode work (RegistrationNativeLedger.empty, before)

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

noncomputable def initial (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) : State (n := n) configuration ready.initial.created ready.initial.credential :=
  (RegistrationNativeLedger.empty,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned, []))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The ordinary record model's physical source state is exactly the existing initialized live-disclosure profile state, with the same source objects, platform and empty source history. -/
theorem initial_source (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    physical configuration ready.initial.created ready.initial.credential
      (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.initial packet.val.2 ready previous := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initial_source
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  let project (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) ×
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Private source KemSK R)) :
      RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
        ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) × History source KemSK) :=
    { stored with backend := (stored.backend.1, stored.backend.2.1, stored.backend.2.2.history) }
  exact congrArg project actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.canonical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial_source
