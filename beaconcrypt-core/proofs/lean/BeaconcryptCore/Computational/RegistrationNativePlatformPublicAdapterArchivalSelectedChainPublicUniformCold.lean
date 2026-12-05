-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
/-! Every reached initialized uniform-root World has the smaller seed-free opaque-chain representation. The field certificates come from direct changed-root source execution. Rebase remains a private operational restoration map; this theorem does not assert entropy independence of the retained state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicUniformCold
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "actualAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

open PqxdhCorrelatedExpand (RootOracle)
open PqxdhCorrelatedExpandHybrid (uniformImpl)

/-- Actual uniform-root initialization and adaptive execution derive the source restoration certificates internally. -/
theorem initialized (target : ratchet.RatchetChain) (selectedAccept : Nat)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (startup : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.Spec (n := n) (source := source)) A)
    (previous : P) (cache : RootOracle.QueryCache)
    (result : (A × TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) × RootOracle.QueryCache)
    (supported : result ∈ support ((simulateQ uniformImpl
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks
        (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation initial.created initial.credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer)
        selected pairs publicKey challenge selectedAccept) work).run
          (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
            (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (initial.state, previous)).1))).run cache)) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native
      (RawCtxSelectedChain.nativeKernel target)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.erase
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld
          (RawCtxSelectedChain.rebase target) result.1.2.1.1.server.world.world.1)) =
      result.1.2.1.1.server.world.world.1 := by
  have kept := RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform.initialized
    setup selected pairs publicKey challenge checks wire route representation view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept
    ensureInit identityIndex serverKeyId initial startup work previous cache result supported
  exact RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_source
    (RawCtxSelectedChain.rebase target) (RawCtxSelectedChain.nativeKernel target)
    (RawCtxSelectedChain.native_rebase target) _ kept.1 kept.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicUniformCold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicUniformCold.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicUniformCold.initialized
