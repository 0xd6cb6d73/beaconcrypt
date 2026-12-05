-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRegisteredPrefix
/-! The original publication passed to TestSchedule exposes the SAME successful physical Ready's stored complete Server pin. Its original public registration client therefore uses the already linked physical prefix, without another pin query or a supplied pin equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat}
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.generator view () 0 0#u64 ()

/-- The SAME attached packet's OWN Ready publishes exactly its stored Ed25519, ML and sender pin fields. -/
theorem control_ready_public_pin :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : {value // value ∈ support raw})
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready →
      RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519 =
          ready.initial.state.server.pin.binding.identity_public_key ∧
        ready.initial.public.mldsaPublic = ready.initial.state.server.pin.public_key ∧
        ready.initial.public.serverKeyId = ready.initial.state.server.pin.binding.identity_key_id := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  intro packet ready returned
  let cfg := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration controlTag controlHmac
  have supported := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    cfg.generator cfg.view cfg.views RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverEd controlHmac)
    cfg.mlGeneration cfg.edGetter cfg.mlGetter () 0 0#u64 () packet ready returned
  have native := RegistrationNativeStartupIdentity.identity
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    source RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit 0 0#u64 ready.initial supported
  obtain ⟨_owned, _owners, _sessions, _consumed, _control, _ml, configured⟩ := control_ready_fields packet ready returned
  refine ⟨?_, configured.2.symm, ?_⟩
  · change RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize
      ready.initial.created.publicIdentity.ed25519 = ready.initial.state.server.pin.binding.identity_public_key
    rw [native.1]
    exact (congrArg (fun binding => binding.identity_public_key) configured.1).trans native.2 |>.symm
  · exact (congrArg (fun binding => binding.identity_key_id) configured.1).symm

/-- The original publication arguments jointly support the same complete physical five-call client, retaining ONE packet, its OWN Ready and ONE original Prepared. -/
theorem physical_prepared_public_registered_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ RegisteredPrefixSupports ready.initial direction stop
            (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
            ready.initial.public.mldsaPublic ready.initial.public.serverKeyId beaconSeed root initialClientH := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_registered_supported (n := n) serverSeed beaconSeed root direction stop
  obtain ⟨edPin, mlPin, keyId⟩ := control_ready_public_pin physical ready returned
  refine ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, ?_⟩
  rw [edPin, mlPin, keyId]
  exact actualPrefix

/-- Any original ordinary public program has exactly the full initialized handleClient run over the SAME constructor fields, private client and H state. -/
theorem control_handle_ordinary_run {A : Type}
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (work : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) A) :
    handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
      (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
        (work publication)) =
    (simulateQ (ordinaryClientH (controlRuntime ready.initial controlPrepared) 0 controlTarget
        ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0)) (work ready.initial.public)).run
      (initialClientH, cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())) := by
  rw [ordinary_client_embed_run]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_public_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_public_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_public_registered_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_public_registered_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_handle_ordinary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_handle_ordinary_run
