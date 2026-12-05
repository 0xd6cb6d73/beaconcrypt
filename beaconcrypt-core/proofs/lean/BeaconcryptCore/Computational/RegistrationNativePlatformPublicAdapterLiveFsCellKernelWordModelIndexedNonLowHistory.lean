-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-! Actual adaptive typed callbacks preserve the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- Actual Get and public post callbacks do not write or consume Server session tokens. -/
theorem nonlow_quiet
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) :
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (n := n) (source := source) (E := E) setup checks (.inl (.inr query))).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet (KemSK := KemSK)) := by
  cases query with
  | inl get =>
    cases get
    simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]
  | inr post =>
    cases post with
    | inl coin =>
      change (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inl (.inl (.world (.inl coin))))) : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) _).AllQueriesSatisfy _
      simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]
    | inr operation =>
      cases operation with
      | hmac key message =>
        change (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
          (.inr (.inr (key, message)))) : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) _).AllQueriesSatisfy _
        simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]
      | hash bytes =>
        change (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
          (.inl (.inl (.world (.inr (.hash bytes)))))) : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) _).AllQueriesSatisfy _
        simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual Get and post preserve the complete private source invariant. -/
theorem nonlow_aligned
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (reply : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Range query)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inr query)))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac after := by
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  have frame : ∀ result ∈ support ((simulateQ modelService (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inr query)))).run before.1),
      result.2.1.1.1.server.sessions = before.1.1.1.1.server.sessions := by
    intro result reached
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions
      setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      _ before.1 result (nonlow_quiet (setup := setup) (checks := checks) query) reached
  obtain ⟨nextInv, nextDesc, next, nextCovered, nextRefs, nextNative⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history
    configuration created credential selected pairs publicKey challenge candidate exposed _ before after reply render store inv desc
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted setup checks (.inl (.inr query))) covered refs native frame called
  exact ⟨nextInv, nextDesc, next, id, nextCovered, nextRefs, nextNative⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual optional KEM reveal preserves the complete private source invariant. -/
theorem reveal_aligned (handle : Nat)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (reply : Option KemSK)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr handle))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac after := by
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  have frame : ∀ result ∈ support ((simulateQ modelService (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr handle))).run before.1),
      result.2.1.1.1.server.sessions = before.1.1.1.1.server.sessions := by
    intro result reached
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions
      setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      _ before.1 result (by simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]) reached
  obtain ⟨nextInv, nextDesc, next, nextCovered, nextRefs, nextNative⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history
    configuration created credential selected pairs publicKey challenge candidate exposed _ before after reply render store inv desc
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted setup checks (.inr handle)) covered refs native frame called
  exact ⟨nextInv, nextDesc, next, id, nextCovered, nextRefs, nextNative⟩

#guard_full_output_values nonlow_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history, nonlow_quiet, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted]
#guard_full_output_values reveal_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.reveal_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.reveal_aligned
