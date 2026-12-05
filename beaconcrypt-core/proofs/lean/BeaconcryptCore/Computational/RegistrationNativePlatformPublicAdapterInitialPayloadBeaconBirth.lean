-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
import BeaconcryptCore.Computational.RegistrationBeaconSeed
/-! Beacon first-record birth follows the actual source initial/receive controller with its fixed KDF replies. Hash and opening remain arbitrary actual replies; no static writer or successful-opening contract is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput)
open RegistrationBeaconBoundSource (PublicAgreement atRoot frame context observe)
open RawCtxSelectedChain (nativeKernel)
open PqxdhServerAuthSendFactor (resolve)
abbrev Spec:=RegistrationRawReceiveBridge.Spec

/-- Fixed source KDF replies are retained; every hash/open request remains an arbitrary oracle reply. -/
def raw (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :QueryImpl Spec (OracleComp Spec)
  | .inl (.initialKdf request)=>pure (.Some (RawCtxSourceHkdf.initialResponse source.crypto request))
  | .inr (.inl request)=>pure (RawCtxSourceHkdf.response source.crypto request)
  | query=>Spec.query query

noncomputable def primitive (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl RawCtxWholeOwner.PrimitiveSpec (OracleComp Spec):=
  raw source ∘ₛ (RegistrationRawReceiveBridge.modelAdapter ∘ₛ RawCtxSourceOpen.nativeAdapter)

private theorem primitive_kdf (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request :SymmetricRatchetKdfRequest):
    primitive source (.inl request)=pure (RawCtxSourceHkdf.response source.crypto request):=by rfl

theorem receive_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
 (erased : Std.Array U8 227#usize)
    (descriptor : PublicAgreement) (root : RootOutput) (kernel : ConcreteRatchetKernel) :
    simulateQ (raw source)
      (RegistrationRawReceiveBridge.finishModel (atRoot descriptor root) <$>
        simulateQ RegistrationRawReceiveBridge.modelAdapter
          (RecordEffectsReceiveProgram.receive erased kernel 1#u64 descriptor.application
            descriptor.binding.associated_data descriptor.candidate.server_binding.identity_key_id)) =
      (fun result => observe descriptor result.1 result.2) <$>
        simulateQ (primitive source)
          (if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
              (absBytes descriptor.binding.associated_data) (frame descriptor) then
            simulateQ RawCtxWholeOwner.adapter (RawCtxOwnerOracle.receive kernel 1#u64 (context descriptor))
          else pure (kernel, .None)) := by
  have exactModel := RecordEffectsReceiveBridge.decoded_native_model erased kernel
    descriptor.candidate.server_binding.identity_key_id [] (frame descriptor) (absBytes descriptor.binding.associated_data)
    descriptor.application descriptor.binding.associated_data rfl rfl
  simp only [RecordEffectsReceiveProgram.decoded, frame, ite_true] at exactModel
  rw [exactModel]
  simp only [simulateQ_map, Functor.map_map, ← QueryImpl.simulateQ_compose]
  rfl


theorem owner_factor (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
 (descriptor : PublicAgreement) (root : RootOutput) :
    (fun result => observe descriptor result.1 result.2) <$>
      simulateQ (primitive source)
        (if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
            (absBytes descriptor.binding.associated_data) (frame descriptor) then
          simulateQ RawCtxWholeOwner.adapter
            (RawCtxOwnerOracle.receive
              (nativeKernel (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root))
                (PqxdhServerAuthBeaconFactor.initial (PqxdhServerAuthSendFactor.other source root)))
              1#u64 (context descriptor))
        else pure
          (nativeKernel (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root))
            (PqxdhServerAuthBeaconFactor.initial (PqxdhServerAuthSendFactor.other source root)), .None)) =
      RegistrationBeaconSeed.labelled (primitive source) source descriptor (PqxdhServerAuthKeySchedule.fromRoot source root) := by
  unfold RegistrationBeaconSeed.labelled
  rw [PqxdhServerAuthCtxMaterial.factor_source]
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (frame descriptor)
  · simp only [valid, ite_true, ← QueryImpl.simulateQ_compose]
    rw [PqxdhServerAuthBeaconFactor.primitive_receive (primitive source) source (primitive_kdf source),
      Functor.map_map]
    exact PqxdhServerAuthBeaconFactor.program_settlement source (primitive source)
      (PqxdhServerAuthSendFactor.factor source root).1
      (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root))
      (observe descriptor) (fun _ _ => rfl) _
      (PqxdhServerAuthBeaconFactor.begin_ready _ 1#u64 (context descriptor) ⟨_, rfl⟩ rfl)
  · simp only [valid, ite_false, simulateQ_pure, map_pure]
    rfl


/-- The actual current source controller, with only its two fixed KDF replies specialized, has the arbitrary-opening sequence-one source program. -/
theorem source_factor (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (erased :Std.Array U8 227#usize) (descriptor :PublicAgreement) (root :RootOutput) :
    simulateQ (raw source ∘ₛRegistrationRawReceiveBridge.nativeAdapter)
      (RegistrationBeaconRecordExecutor.begin (atRoot descriptor root))=
      RegistrationBeaconSeed.labelled (primitive source) source descriptor (PqxdhServerAuthKeySchedule.fromRoot source root):=by
  rw [QueryImpl.simulateQ_compose,RegistrationBeaconPostRootServices.beacon_exact erased]
  have started:=(PqxdhBeaconPhase2Publication.initial_request descriptor.candidate
    (PqxdhRootTableInitialization.rootArray root)).1
  simp only [RegistrationBeaconPostRootServices.beacon,registration.begin_beacon_completion,atRoot,
    ratchet.RatchetChain.as_bytes,started,bind_tc_ok,RegistrationBeaconPostRootServices.continueWith,
    RegistrationBeaconPostRootServices.fromInitial,registration.BeaconInitialKdf.request,
    pqxdh.concrete.InitialRatchetKdfPending.impl.request,PqxdhInitialRatchetComplementarity.beaconPending,
    simulateQ_bind,simulateQ_spec_query,raw,pure_bind]
  have kernelRun:=PqxdhBeaconPhase2Publication.normalInitial_exact
    (PqxdhInitialRatchetComplementarity.beaconPending (PqxdhRootTableInitialization.rootArray root))
    (RawCtxSourceHkdf.initialResponse source.crypto
      ⟨PqxdhRootTableInitialization.rootArray root,INITIAL_RATCHET_INFO⟩)
  have initialEq:=PqxdhServerAuthBeaconFactor.initial_source source root
  simp only [PqxdhInitialRatchetComplementarity.beaconPending] at kernelRun initialEq
  rw [initialEq] at kernelRun
  rw [kernelRun]
  simp only [RawCtxInterpretedOpening.bindResult]
  exact (receive_source source erased descriptor root _).trans (owner_factor source descriptor root)

private theorem observe_kernel (descriptor :PublicAgreement) (kernel :ConcreteRatchetKernel)
    (reply :core.option.Option RawCtxWholeOwner.Decrypted) (completed :registration.CompletedBeacon)
    (actual :observe descriptor kernel reply=.ok (.Ok completed)) :completed.kernel=kernel:=by
  cases reply with
  | none=>cases actual
  | some opened=>
    simp only [observe,RegistrationRawReceiveBridge.finishAdmission] at actual
    cases represented:RegistrationAuthenticationShared.openedBytes (some opened.plaintext) with
    | none=>simp only [represented] at actual;cases actual
    | some plaintext=>
      rw [represented] at actual
      dsimp only at actual
      split_ifs at actual
      · exact congrArg registration.CompletedBeacon.kernel
          (core.result.Result.Ok.inj (RustM.ok.inj actual)).symm
      · cases actual

/-- Every arbitrary hash/open reply path of the source program retains its exact complete post-sequence-one kernel on success. -/
theorem program_kernel (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (descriptor :PublicAgreement) (output :PqxdhServerAuthKeySchedule.Output) (completed :registration.CompletedBeacon)
    (supported :.ok (.Ok completed)∈support
      (simulateQ (primitive source) (RegistrationBeaconSeed.program source descriptor output))) :
    completed.kernel=PqxdhRecordLiftWorld.kernel .beacon
      (PqxdhOrderedChainHybrids.nextChain output.1,output.2):=by
  unfold RegistrationBeaconSeed.program at supported
  split at supported
  · simp only [simulateQ_map,support_map,Set.mem_image] at supported
    obtain ⟨reply,_,actual⟩:=supported
    exact observe_kernel descriptor _ reply completed actual
  · simp only [simulateQ_pure,support_pure,Set.mem_singleton_iff] at supported
    cases supported

private theorem support_project {S A Q D :Type} {spec :OracleSpec Q} {target :OracleSpec D}
    (actual :QueryImpl spec (StateT S ProbComp)) (model :QueryImpl spec (OracleComp target))
    (queries : ∀ query before result, result ∈ support ((actual query).run before) → result.1 ∈ support (model query))
    (work :OracleComp spec A) (before :S) (result :A×S)
    (supported :result∈support ((simulateQ actual work).run before)) :result.1∈support (simulateQ model work):=by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value=>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at supported ⊢
    cases supported
    rfl
  | query_bind query next ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at supported ⊢
    obtain ⟨reply,called,continued⟩:=supported
    exact ⟨reply.1,queries query before reply called,ih reply.1 reply.2 result continued⟩

variable {n :Nat} {I KemSK P Reader Response :Type} {base :OracleSpec I}

private theorem actual_query (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :PqxdhServerAuthExperiment.Setup base KemSK) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (query :RegistrationRecordPrimitives.Spec.Domain)
    (before :RegistrationNativePlatformSdkReification.Backend n KemSK×P)
    (result :RegistrationRecordPrimitives.Spec.Range query×(RegistrationNativePlatformSdkReification.Backend n KemSK×P))
    (supported :result∈support ((RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec query).run before)) :
    result.1∈support ((raw setup.source ∘ₛRegistrationRawReceiveBridge.nativeAdapter) query):=by
  cases query with
  | initialKdf request=>
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.initial_run] at supported
    simp only [support_pure,Set.mem_singleton_iff] at supported
    cases supported
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw,
      support_pure,Set.mem_singleton_iff]
  | ratchetKdf request=>
    obtain ⟨after,called⟩:=RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.ratchet_run coins setup codec request before
    rw [called] at supported
    simp only [support_pure,Set.mem_singleton_iff] at supported
    cases supported
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_bind,
      simulateQ_spec_query,simulateQ_pure,raw,pure_bind,support_pure,Set.mem_singleton_iff]
  | rootKdf request=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _
  | adHash request=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _
  | hash transcript=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _
  | openAead request=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _
  | «seal» request=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _
  | write request=>
    simp only [QueryImpl.apply_compose,RegistrationRawReceiveBridge.nativeAdapter,simulateQ_spec_query,raw]
    exact mem_support_query _ _

/-- Actual physical callback support internally specializes only the two source KDF replies; arbitrary hash/open effects need no equation or successful-opening premise. -/
theorem physical_kernel (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :PqxdhServerAuthExperiment.Setup base KemSK) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (erased :Std.Array U8 227#usize) (descriptor :PublicAgreement) (root :RootOutput)
    (completed :registration.CompletedBeacon) (before after :RegistrationNativePlatformSdkReification.Backend n KemSK×P)
    (supported :(.ok (.Ok completed),after)∈support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.begin (atRoot descriptor root))).run before)) :
    completed.kernel=PqxdhRecordLiftWorld.kernel .beacon
      (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot setup.source root).1,
        (PqxdhServerAuthKeySchedule.fromRoot setup.source root).2):=by
  have possible:=support_project (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
    (raw setup.source ∘ₛRegistrationRawReceiveBridge.nativeAdapter) (actual_query coins setup codec)
    (RegistrationBeaconRecordExecutor.begin (atRoot descriptor root)) before (.ok (.Ok completed),after) supported
  rw [source_factor setup.source erased descriptor root,RegistrationBeaconSeed.labelled_program] at possible
  exact program_kernel setup.source descriptor _ completed possible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.receive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.receive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.owner_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.owner_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.source_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.source_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.program_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.program_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.physical_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.physical_kernel
