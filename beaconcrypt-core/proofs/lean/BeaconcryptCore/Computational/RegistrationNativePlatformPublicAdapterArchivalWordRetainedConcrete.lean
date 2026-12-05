-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
/-! The higher word/provider coupling is instantiated with the existing complete actual native/Current service. Pin, mandatory authentication, replay insertion, live stateful reservation, record helpers and writer parameters stay exactly those of that implementation. No ambient correspondence premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete
open BeaconcryptCore.Refinement
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient
open PqxdhKemIndCca
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
open RegistrationNativePlatformPublicAdapterArchivalWordRetained (implementation)

/-- The actual native factory internally supplies mandatory authentication, live reservation and retention, while every reached result has the same private original Word-root/token receipt extension. -/
theorem typedAccept_supported
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) (receipts : State)
    (result : RustM (Option Nat) × RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup nativeAmbient
      selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended, extended ∈ support ((simulateQ (implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts)) ∧
      result = (extended.1, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.2.1) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_supported setup nativeAmbient
    selected pairs publicKey challenge candidate checks packet before receipts result supported

/-- The same internally instantiated source factory preserves the actual retained token, complete native/provider state and original root Read list with arbitrary persistent real cache/history. -/
theorem typedAccept_book (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) (receipts : State)
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id (fun result => RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate result.1)) <$>
      (simulateQ (implementation (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient
        selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts) =
    Prod.map id RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.bookProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup nativeAmbient selected pairs publicKey challenge candidate)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).1,
        book, (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).2) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_book setup correct nativeAmbient
    selected pairs publicKey challenge candidate checks packet before receipts book

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete.typedAccept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete.typedAccept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete.typedAccept_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete.typedAccept_book
