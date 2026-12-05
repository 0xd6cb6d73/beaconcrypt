-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup
/-! Actual uniform-root indexed execution directly preserves source seed bookkeeping. The initialized endpoint uses the same original constructor and pure pin-selection prefix. No real-root distance or functional root contract is used to transfer the invariant. -/open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform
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

/-- Every supported complete indexed uniform-root run preserves the actual source seed/use fields, including its full native/provider and persistent root cache. -/
theorem program (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.Spec (n := n) (source := source)) A)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (cache : RootOracle.QueryCache)
    (result : (A × TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) × RootOracle.QueryCache)
    (supported : result ∈ support ((simulateQ uniformImpl
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks actualAmbient
        selected pairs publicKey challenge selectedAccept) work).run before)).run cache)) :
    clientFields result.1.2.1.1 = clientFields before.1.1 := by
  let candidate : MlKemSharedSecret := List.Vector.replicate 32 0
  rw [RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.program
    setup checks actualAmbient selected pairs publicKey challenge candidate selectedAccept] at supported
  rw [support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed.program
    setup selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac)
    checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedAccept work (before, cache) actual called

/-- The same original native initialization and complete actual uniform-root indexed continuation keep the auxiliary table empty and every role unused. -/
theorem initialized (selectedAccept : Nat)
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
    result.1.2.1.1.server.world.world.1.seeds = PqxdhRecordLiftLazyTable.initial ∧
      ∀ slot role, result.1.2.1.1.server.world.world.1.used slot role = false := by
  have preserved := program setup selected pairs publicKey challenge checks wire route representation initial.created initial.credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept work
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
      (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (initial.state, previous)).1) cache result supported
  have started := RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.initialized
    setup ensureInit identityIndex serverKeyId initial startup
  exact ⟨(congrArg Prod.fst preserved).trans started.1,
    fun slot role => (congrFun (congrFun (congrArg Prod.snd preserved) slot) role).trans (started.2 slot role)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectUniform.initialized
