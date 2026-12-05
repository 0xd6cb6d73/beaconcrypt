-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup

/-! Actual honest-root instrumentation and concrete low parsing preserve the original seed bookkeeping. The initialized endpoint derives emptiness from the same actual constructor and pure pin-selection prefix. The exact real-root erasure uses the existing functional root implementation contract; no invariant is inferred across a cryptographic distance hop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot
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

/-- Real root instrumentation retains the exact untouched physical seed fields, while preserving arbitrary earlier Book and HMAC history. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : Native) (previous : P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (result : A × (Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation impl setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous), book))) :
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.fields result.2.1 =
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.nativeFields before := by
  have projected : (result.1,result.2.1) ∈ support
      (Prod.map id Prod.fst <$> (simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation impl setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous), book)) := by
    rw [support_map]
    exact ⟨result,supported,rfl⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real impl setup correct,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.program_real] at projected
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.program setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer work before previous (result.1,result.2.1) projected

/-- The actual concrete low source tree retains seed bookkeeping beside its private root Book. -/
theorem low_program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Native) (previous : P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (result : A × (Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation (n := n) setup checks RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous), book))) :
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.fields result.2.1 =
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.nativeFields before := by
  have parsed : simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks) work =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (simulateQ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter work)) := by
    change simulateQ (QueryImpl.compose (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
      (QueryImpl.compose (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter)) work = _
    simp only [QueryImpl.simulateQ_compose]
  rw [parsed] at supported
  exact program setup checks RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer correct _ before previous book result supported

/-- The same original native startup and complete adaptive RootTyped low continuation leave the actual seed table empty and all role-use bits false. -/
theorem initialized (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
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
    result.2.1.1.1.server.world.world.1.seeds = PqxdhRecordLiftLazyTable.initial ∧
      ∀ slot role, result.2.1.1.1.server.world.world.1.used slot role = false := by
  have kept := low_program setup checks route representation initial.created initial.credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer correct work initial.state previous book result supported
  have cold := RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.start setup ensureInit identityIndex serverKeyId initial startup
  have exactFields := kept.trans cold
  exact ⟨congrArg Prod.fst exactFields, fun slot role => congrFun (congrFun (congrArg Prod.snd exactFields) slot) role⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.low_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.low_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRoot.initialized
