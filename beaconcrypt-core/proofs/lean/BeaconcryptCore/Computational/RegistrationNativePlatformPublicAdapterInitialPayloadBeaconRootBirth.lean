-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth
/-! Actual physical Beacon completion retains precisely the post-sequence-one private initializer and first-message handles at its own source agreement root. Every actual hash/open effect is retained in the premise; no independent root, static writer or supplied postkernel equation occurs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput)
open RawCtxSourceChainHandles (chainOf Chain)

/-- The current source initializer and its two distinct role handles select the same actual initial chain byte values. -/
theorem initial_chains (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root :RootOutput) :
    RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root)=
        chainOf source id (.initialFirst (.root (RawCtxFreshChainCut.concreteChain root))) ∧
      RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.other source root)=
        chainOf source id (.initialSecond (.root (RawCtxFreshChainCut.concreteChain root))):=by
  have actual:=RawCtxChainInitialization.initial_source source id true (.root (RawCtxFreshChainCut.concreteChain root))
  have sameResponse:RawCtxSourceHkdf.initialResponse source.crypto=PqxdhRootTableInitialization.initialResponse source.crypto:=rfl
  have actual':PqxdhRootTableInitialization.initialKernelRun source true root=
      RawCtxSourceChainHandles.nativeKernel source id <$>
        RawCtxChainInitialization.initialHandles true (.root (RawCtxFreshChainCut.concreteChain root)):=by
    simpa only [PqxdhRootTableInitialization.initialKernelRun,RawCtxInitializedKdfFamily.initialReply,
      ite_true,RawCtxSourceChainHandles.chainOf,id_eq,RawCtxFreshChainCut.concreteChain,
      PqxdhRootTableInitialization.rootArray,sameResponse] using actual
  have factored:=PqxdhServerAuthSendFactor.initial_factor_beacon source root
  have same:=factored.symm.trans actual'
  have chains:=congrArg (Functor.map (fun kernel:ConcreteRatchetKernel=>(kernel.refined.send_chain,kernel.refined.receive_chain))) same
  change RustM.ok (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.other source root),
      RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root))=
    RustM.ok (chainOf source id (.initialSecond (.root (RawCtxFreshChainCut.concreteChain root))),
      chainOf source id (.initialFirst (.root (RawCtxFreshChainCut.concreteChain root)))) at chains
  exact ⟨congrArg Prod.snd (RustM.ok.inj chains),congrArg Prod.fst (RustM.ok.inj chains)⟩

/-- The actual same-input ratchet reply advances the first initializer half to next(initialFirst(root)), including byte aliases. -/
theorem next_chain (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root :RootOutput) :
    RawCtxFreshChainCut.concreteChain (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1)=
      chainOf source id (.next (.initialFirst (.root (RawCtxFreshChainCut.concreteChain root)))):=by
  have decoded:=congrArg Prod.fst (PqxdhServerAuthCtxMaterial.factor_decoded (PqxdhServerAuthKeySchedule.fromRoot source root))
  rw [PqxdhServerAuthCtxMaterial.factor_source] at decoded
  change (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response source.crypto
      (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthSendFactor.target source root))))).1=_ at decoded
  rw [(initial_chains source root).1] at decoded
  exact decoded.symm

/-- The entire role-directed source kernel, including all counters and skipped slots, is the private handle constructor at that same root. -/
theorem root_kernel (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root :RootOutput) :
    RawCtxSourceChainHandles.nativeKernel source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon (RawCtxFreshChainCut.concreteChain root)=
      .ok (PqxdhRecordLiftWorld.kernel .beacon
        (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1,
          (PqxdhServerAuthKeySchedule.fromRoot source root).2)):=by
  have kernel:=PqxdhRecordLiftWorld.kernel_exact .beacon
    (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1,
      (PqxdhServerAuthKeySchedule.fromRoot source root).2)
  have opposite:=congrArg Prod.snd (PqxdhServerAuthCtxMaterial.factor_source source root)
  change (PqxdhServerAuthKeySchedule.fromRoot source root).2=PqxdhServerAuthSendFactor.other source root at opposite
  change ConcreteRatchetKernel.from_counters 0#u64 1#u64
    (RawCtxFreshChainCut.concreteChain (PqxdhServerAuthKeySchedule.fromRoot source root).2)
    (RawCtxFreshChainCut.concreteChain (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1))=_ at kernel
  rw [opposite,(initial_chains source root).2,next_chain,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_native] at kernel
  simpa only [opposite] using kernel

variable {n :Nat} {I KemSK P Reader Response :Type} {base :OracleSpec I}

/-- Actual supported current Beacon fromInitial success is born at its consumed agreement root and the exact post-sequence-one private handles. -/
theorem physical_initial (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :PqxdhServerAuthExperiment.Setup base KemSK) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (erased :Std.Array U8 227#usize) (agreed :agreement.BeaconAgreement) (initial :registration.BeaconInitialKdf)
    (began :registration.begin_beacon_completion agreed=.ok initial)
    (completed :registration.CompletedBeacon) (before after :RegistrationNativePlatformSdkReification.Backend n KemSK×P)
    (supported :(.ok (.Ok completed),after)∈support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before)) :
    RawCtxSourceChainHandles.nativeKernel setup.source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon agreed.root=.ok completed.kernel:=by
  let root:=RawCtxSelectedQueryTrace.rootVector agreed.root
  let descriptor:RegistrationBeaconBoundSource.PublicAgreement:=⟨agreed.candidate,agreed.binding,agreed.application_ciphertext⟩
  have agreementEq:RegistrationBeaconBoundSource.atRoot descriptor root=agreed:=by
    change {agreed with root:=RawCtxFreshChainCut.concreteChain root}=agreed
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector]
  have actual :(.ok (.Ok completed),after)∈support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.begin agreed)).run before):=by
    simpa only [RegistrationBeaconRecordExecutor.begin,began,RegistrationBeaconRecordExecutor.continueWith] using supported
  rw [←agreementEq] at actual
  have kernel:=RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.physical_kernel coins setup codec erased
    descriptor root completed before after actual
  have native:=root_kernel setup.source root
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector] at native
  exact native.trans (congrArg RustM.ok kernel.symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.initial_chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.initial_chains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.next_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.next_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.root_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.root_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial
