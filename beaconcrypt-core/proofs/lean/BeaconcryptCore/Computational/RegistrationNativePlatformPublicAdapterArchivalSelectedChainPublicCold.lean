-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
/-! Actual initialized source execution supplies the seed/use certificates for the smaller opaque-chain World internally. The full constructor, current low program, private Root Book and platform state are the same reached execution. Reconstructing its live kernel representation is an operational source law; rebase and the retained source state are not an entropy-safe sampler or a secrecy premise. The root interpreter here is actualExtract only. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicCold
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "impl" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

theorem initialized (target : ratchet.RatchetChain) (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (startup : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (previous : P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (result : A × (Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation (n := n) setup checks RegistrationNativeConcreteCodec.wire route representation initial.created initial.credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (initial.state, previous), book))) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native
      (RawCtxSelectedChain.nativeKernel target)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.erase
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld
          (RawCtxSelectedChain.rebase target) result.2.1.1.1.server.world.world.1)) =
      result.2.1.1.1.server.world.world.1 := by
  have fields := RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.initialized
    setup checks route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    correct ensureInit identityIndex serverKeyId initial startup work previous book result supported
  exact RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_source
    (RawCtxSelectedChain.rebase target) (RawCtxSelectedChain.nativeKernel target)
    (RawCtxSelectedChain.native_rebase target) _ fields.1 fields.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicCold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicCold.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicCold.initialized
