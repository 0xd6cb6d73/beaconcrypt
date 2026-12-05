-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlTypedAcceptSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceObservedAccept
/-! The same actual cold state executes Create, Bundle and typed H Accept in order. The actual Bundle packet supplies both parser facts, its full frontend frame supplies the reached empty replay store, and actual Accept supplies the root receipt and one-use slot. Empty initial consumed IDs are derived internally from the same original physical packet’s own Ready. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Actual cold publication supplies its own parsed packet and reached replay store to actual Accept, retaining all three complete support witnesses and root provenance. -/
def FirstPhaseSupports {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput) (exposed : Bool) (index : Nat)
    : Prop :=
    let cfg := controlRuntime initial prepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    let impl := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ createdAfter raw published packet keys ready observed after,
      (.ok (some before.1.1.beacons.length), createdAfter) ∈ support (simulateQ impl
        ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge edPin mlPin keyId).run before)) ∧
      (.ok (some raw), published) ∈ support (simulateQ impl
        ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge cfg.writer before.1.1.beacons.length).run createdAfter)) ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) = some (cfg.setup.joint.publicKeys seed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      (TranscriptAuthParts.absSlice raw).length = 1490 ∧
      ((.ok (some 0), observed), after) ∈ support (simulateQ impl
        ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge exposed cfg.reserveRegistration index packet).run published)) ∧
      after.1.1.server.sessions = [some ready] ∧ ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenReceipt ([], published) (observed, after) 0 ∧
      InvW cfg.setup.hmac after

/-- The actual publication and Accept support bundle is derived from the local original constructor replay fact. -/
theorem publication_accept_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput) (exposed : Bool) (index : Nat)
    (initialEmpty : initial.state.server.consumed = []) :
    FirstPhaseSupports initial prepared world stop edPin mlPin keyId seed exposed index := by
  dsimp only [FirstPhaseSupports]
  let cfg := controlRuntime initial prepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let impl := CellService.impl cfg.setup.source world stop + CellService.coins
  obtain ⟨createdAfter, raw, published, packet, keys, created, bundled, decoded, identityRead, tupleRead, size, image, prior⟩ :=
    cold_publication_supported initial prepared world stop edPin mlPin keyId seed
  have consumed := congrArg (fun current => current.consumed) image
  have roster := congrArg (fun current => current.sessions) image
  have pin := congrArg (fun current => current.pin) image
  have publishedEmpty : published.1.1.server.consumed = [] := consumed.trans initialEmpty
  have publishedRoster : published.1.1.server.sessions = [] := roster
  obtain ⟨ready, observed, after, accepted, stored, bound, _pin, _control⟩ := control_accept_h_supported initial prepared
    exposed index world stop packet (cfg.setup.joint.publicKeys seed).ed25519 keys identityRead tupleRead published publishedEmpty
  have acceptedZero : ((.ok (some 0), observed), after) ∈ support (simulateQ impl
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run published)) := by
    simpa only [publishedRoster, List.length_nil] using accepted
  have sessions : after.1.1.server.sessions = [some ready] := by
    simpa only [publishedRoster, List.nil_append] using stored
  have receipt := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_success cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index cfg.reserveRegistration
    packet published ((.ok (some 0), observed), after) 0
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ acceptedZero) rfl
  have invariant := RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv_simulated cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index
    impl packet published ((.ok (some 0), observed), after) prior acceptedZero
  exact ⟨createdAfter, raw, published, packet, keys, ready, observed, after, created, bundled, decoded, identityRead,
    tupleRead, size, acceptedZero, sessions, bound.trans pin, receipt, invariant⟩

/-- The original deterministic tagged preparation retains two distinct logical private-pair positions. -/
def controlPrepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit :=
  ⟨PqxdhHypothesisWitness.zeroKemKey, PqxdhHypothesisWitness.zeroCiphertext,
    [(PqxdhHypothesisWitness.zeroKemKey, ()), (PqxdhHypothesisWitness.zeroKemKey, ())]⟩

/-- The literal original chosen/other/encapsulation sampler yields this preparation in its original order, without an extra root draw. -/
theorem control_prepare_run :
    RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      controlBudget.create controlTarget.2 = pure controlPrepared := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem, controlBudget, controlTarget,
    PqxdhLiveKemSelection.sampleFamily, simulateQ_pure, pure_bind]
  rfl

/-- Equal original pair bytes occupy two distinct original private positions; no byte inequality or index collapse is asserted. -/
theorem control_prepared_positions : controlPrepared.pairs.length = 2 ∧
    controlPrepared.pairs[0]? = some (PqxdhHypothesisWitness.zeroKemKey, ()) ∧
    controlPrepared.pairs[1]? = some (PqxdhHypothesisWitness.zeroKemKey, ()) ∧ (0 : Fin 2) ≠ 1 :=
  ⟨rfl, rfl, rfl, by decide⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- A genuine original physical packet and its own Ready discharge the constructor replay fact and supply the same complete Create/Bundle/Accept support bundle. -/
theorem physical_first_phase_supported {n : Nat}
    (serverSeed beaconSeed : PqxdhSecretInputKdf.RootOutput)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (exposed : Bool) (index : Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧
        ready.initial.state.beacons = [] ∧
        FirstPhaseSupports ready.initial prepared world stop edPin mlPin keyId beaconSeed exposed index := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨physical, sampled, ready, returned, retained⟩ := physical_seed_support (n := n) serverSeed
  obtain ⟨_owned, owners, _sessions, consumed, _counter, _pin, _configured⟩ := control_ready_fields physical ready returned
  exact ⟨physical, sampled, ready, returned, retained, owners,
    publication_accept_supported ready.initial prepared world stop edPin mlPin keyId beaconSeed exposed index consumed⟩

/-- The same original physical Ready branch consumes one genuinely sampled original Prepared and its complete first-phase support bundle. -/
theorem physical_prepared_first_phase_supported {n : Nat}
    (serverSeed beaconSeed : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (exposed : Bool) (index : Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          FirstPhaseSupports ready.initial prepared world stop edPin mlPin keyId beaconSeed exposed index := by
  obtain ⟨physical, sampled, ready, returned, retained, owners, supported⟩ := physical_first_phase_supported
    (n := n) serverSeed beaconSeed controlPrepared world stop edPin mlPin keyId exposed index
  refine ⟨physical, sampled, ready, returned, retained, owners, controlPrepared, ?_, rfl, supported⟩
  rw [control_prepare_run, mem_support_pure_iff]

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FirstPhaseSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FirstPhaseSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_accept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_accept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_first_phase_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_first_phase_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlPrepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlPrepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepared_positions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepared_positions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_first_phase_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_first_phase_supported
