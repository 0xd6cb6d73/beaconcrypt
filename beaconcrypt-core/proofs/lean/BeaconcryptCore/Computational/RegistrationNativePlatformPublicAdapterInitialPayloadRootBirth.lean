-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
import BeaconcryptCore.Computational.RawCtxChainInitialization
/-! The actual source initializer and stateful first-record trace identify the real initializer-chain partition and first-message post-registration kernel. The root comes from the consumed agreement and the actual source hash admission; no inverse material lookup or static writer is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth
open BeaconcryptCore.Refinement
open RegistrationRecords
open RawCtxSourceChainHandles RawCtxChainInterpretation RawCtxMaterialInterpretation

/-- Source hash admission fixes the exact supplied root and the initializer’s64-byte role partition. -/
theorem initial_kernel (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (control :pqxdh.ServerState) (pin :session.ServerAuthenticationPin) (availability :pqxdh.KeyIdAvailability)
    (agreement :agreement.ServerAgreement) (application :Slice U8) (initial :registration.ServerInitialKdf)
    (began :RegistrationAd.ServerAdmission control pin availability agreement application initial) :
    pqxdh.concrete.resume_initial_ratchet_kdf initial.pending
      (RawCtxSourceHkdf.initialResponse source.crypto ⟨agreement.root.bytes,ratchet.INITIAL_RATCHET_INFO⟩)=
      ConcreteRatchetKernel.from_counters 0#u64 0#u64
        (chainOf source id (.initialFirst (.root agreement.root))) (chainOf source id (.initialSecond (.root agreement.root))) :=by
  rw [RegistrationSeedKernel.server_pending control pin availability agreement application initial began]
  have initialSource:=RawCtxChainInitialization.initial_source source id false (.root agreement.root)
  have kernelSource:=RawCtxChainInitialization.kernel_new source id (.initialFirst (.root agreement.root)) (.initialSecond (.root agreement.root))
  have same:=initialSource.trans kernelSource.symm
  change _=ConcreteRatchetKernel.new _ _
  simpa only [RawCtxInitializedKdfFamily.initialReply,
    RawCtxChainInitialization.initialHandles,RawCtxChainInitialization.initialSend,RawCtxChainInitialization.initialReceive,
    Bool.false_eq_true,ite_false,RawCtxSourceChainHandles.chainOf,
    PqxdhConcreteSession.initializeServer_eq,id_eq] using same

variable {n :Nat} {I KemSK P Reader Response :Type} {base :OracleSpec I}

/-- The actual physical first-record trace is born from its consumed agreement root and the exact post-sequence-one private handles. -/
theorem physical_trace (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :PqxdhServerAuthExperiment.Setup base KemSK) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    {sealing :RegistrationNativePlatformRecordTrace.Seal (RegistrationNativePlatformSdkReification.Backend n KemSK×P)}
    {hash :RegistrationNativePlatformRecordTrace.Hash (RegistrationNativePlatformSdkReification.Backend n KemSK×P)}
    {write :RegistrationNativePlatformRecordTrace.Write (RegistrationNativePlatformSdkReification.Backend n KemSK×P)}
    {initial :registration.ServerInitialKdf} {completed :registration.ServerResponseHash}
    {before after :RegistrationNativePlatformSdkReification.Backend n KemSK×P}
    (trace :RegistrationNativePlatformRecordTrace.Trace
      (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
      sealing hash write initial completed before after)
    (control :pqxdh.ServerState) (pin :session.ServerAuthenticationPin) (availability :pqxdh.KeyIdAvailability)
    (agreement :agreement.ServerAgreement) (application :Slice U8)
    (began :RegistrationAd.ServerAdmission control pin availability agreement application initial) :
    nativeKernel setup.source id <$>RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server agreement.root=
      .ok completed.kernel :=by
  obtain ⟨initialReply,ratchetReply⟩:=RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.trace_replies coins setup codec trace
  have pending:=RegistrationSeedKernel.server_pending control pin availability agreement application initial began
  have requested:=trace.initialRequested
  have initialRequest:trace.initialRequest=⟨agreement.root.bytes,ratchet.INITIAL_RATCHET_INFO⟩:=by
    change RustM.ok initial.pending.request=RustM.ok trace.initialRequest at requested
    rw [pending] at requested
    exact (RustM.ok.inj requested).symm
  obtain ⟨kernel,next,aead,context,kernelRun,initialRun,ratchetRun,sent⟩:=RegistrationSeedKernel.source_send initial
    (RawCtxSourceHkdf.initialResponse setup.source.crypto trace.initialRequest)
    (RawCtxSourceHkdf.response setup.source.crypto trace.ratchetRequest)
  have initialResumed:=trace.initialResumed
  rw [initialReply] at initialResumed
  have nextEq:next=trace.ratchet:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using initialRun.symm.trans initialResumed
  have ratchetResumed:=trace.ratchetResumed
  rw [ratchetReply,←nextEq] at ratchetResumed
  have aeadEq:aead=trace.aead:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using ratchetRun.symm.trans ratchetResumed
  have rootKernel:ConcreteRatchetKernel.from_counters 0#u64 0#u64
      (chainOf setup.source id (.initialFirst (.root agreement.root)))
      (chainOf setup.source id (.initialSecond (.root agreement.root)))=.ok kernel:=by
    rw [←initial_kernel setup.source control pin availability agreement application initial began]
    simpa only [initialRequest] using kernelRun
  obtain ⟨prefixKernel,_,prefixNext,prefixKernelRun,_,_,prefixRun,_,_,_,_,_,input,info⟩:=server_kdf_prefix_refines initial
    (RawCtxSourceHkdf.initialResponse setup.source.crypto trace.initialRequest)
  have prefixKernelEq:prefixKernel=kernel:=RustM.ok.inj (prefixKernelRun.symm.trans kernelRun)
  have prefixNextEq:prefixNext=trace.ratchet:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using prefixRun.symm.trans initialResumed
  rw [prefixNextEq,prefixKernelEq] at input
  rw [prefixNextEq] at info
  have stepRequested:=trace.ratchetRequested
  change RustM.ok trace.ratchet.pending.pending.request=RustM.ok trace.ratchetRequest at stepRequested
  have stepRequest:trace.ratchetRequest=RawCtxChainSend.nativeRequest kernel.refined.send_chain:=by
    calc trace.ratchetRequest=trace.ratchet.pending.pending.request:=(RustM.ok.inj stepRequested).symm
         _=⟨kernel.refined.send_chain.bytes,ratchet.SYM_RATCHET_INFO⟩:=congrArg₂ ratchet.SymmetricRatchetKdfRequest.mk input info
  have sendChain:kernel.refined.send_chain=chainOf setup.source id (.initialFirst (.root agreement.root)):=by
    have projected:=congrArg (Functor.map (fun current:ConcreteRatchetKernel=>current.refined.send_chain)) rootKernel
    change RustM.ok (chainOf setup.source id (.initialFirst (.root agreement.root)))=RustM.ok kernel.refined.send_chain at projected
    exact (RustM.ok.inj projected).symm
  rw [sendChain] at stepRequest
  have decoded:=(BeaconcryptCore.PanicFreedom.ratchet_step_from_response_ok
    (RawCtxSourceHkdf.response setup.source.crypto trace.ratchetRequest)).choose_spec
  have stepped:=PqxdhRecordLiftSeed.sendOne_from_counters
    (chainOf setup.source id (.initialFirst (.root agreement.root))) (chainOf setup.source id (.initialSecond (.root agreement.root)))
    (RawCtxSourceHkdf.response setup.source.crypto trace.ratchetRequest) _ decoded context (.None :core.option.Option Unit)
  rw [rootKernel,bind_tc_ok,sent] at stepped
  have advancedChain:(BeaconcryptCore.PanicFreedom.ratchet_step_from_response_ok
      (RawCtxSourceHkdf.response setup.source.crypto trace.ratchetRequest)).choose.chain=
      chainOf setup.source id (.next (.initialFirst (.root agreement.root))):=by
    rw [stepRequest]
    rfl
  rw [advancedChain,RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_native] at stepped
  obtain ⟨current,currentRun⟩:=RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_total agreement.root
  rw [currentRun] at stepped
  have kernels:aead.pending.seal.advanced=nativeKernel setup.source id current:=by
    exact congrArg Prod.fst (Option.some.inj (RustM.ok.inj stepped))
  rw [currentRun]
  change RustM.ok (nativeKernel setup.source id current)=RustM.ok completed.kernel
  apply congrArg RustM.ok
  rw [←kernels,aeadEq,←RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth.trace_kernel trace]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.initial_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.initial_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.physical_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.physical_trace
