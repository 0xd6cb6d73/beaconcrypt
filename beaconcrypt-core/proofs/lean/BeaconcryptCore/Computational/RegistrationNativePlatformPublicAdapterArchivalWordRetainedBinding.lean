-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedConcrete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector
/-! Actual successful retention has a same-run original Word/authentication/token Binding. Controller success derives the pending descriptor internally; no uniqueness of root inputs or identifiers is inferred. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev WordState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev ActualState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

/-- Every actual successful typed Accept has a same-run original Word/authentication/token Binding append with the exact returned handle, literal packet and full native/provider/root-trace projection. -/
theorem typedAccept_supported (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State)
    (after : ActualState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended binding, (.ok (some handle), extended) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts)) ∧
      extended.2.retained = receipts.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.1 := by
  obtain ⟨extended, called, projected⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_supported
    setup ambient selected pairs publicKey challenge candidate checks packet before receipts (.ok (some handle), after) supported
  rcases extended with ⟨returned, next, final⟩
  dsimp only at projected
  have same := Prod.mk.inj projected
  rw [← same.1] at called
  obtain ⟨binding, appended, handleEq, packetEq⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    checks packet handle (before, receipts) (next, final) called
  exact ⟨(next, final), binding, called, appended, handleEq, packetEq, same.2⟩

abbrev CollectedState := (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.Base
  (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State) ×
  RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.Trace (n := n) (source := source) (P := P) (KemSK := KemSK)

/-- The same successful actual collector callback has an original pending Word/authentication/token Binding in its supported receipt extension; exact before-state/root occurrence ancestry remains in the actual collector. -/
theorem collector_supported (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (wordBefore : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State)
    (before after : CollectedState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (aligned : RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.project setup.hmac before =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordBefore)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before)) :
    ∃ extended binding, (.ok (some handle), extended) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (wordBefore, receipts)) ∧
      extended.2.retained = receipts.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.project setup.hmac after =
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.1 := by
  have projected : (.ok (some handle), RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.project setup.hmac after) ∈ support
      (Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.project setup.hmac) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
          (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
            setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
          (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before) := by
    rw [support_map]
    exact Set.mem_image_of_mem (Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.project setup.hmac)) supported
  rw [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.program setup correct, aligned] at projected
  exact typedAccept_supported setup ambient selected pairs publicKey challenge candidate checks packet handle wordBefore receipts _ projected

section Concrete
open BeaconcryptCore.Refinement
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient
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

/-- The actual source native/Current factory supplies every authentication, live reservation and token-retention operation internally; successful output has its original same-run Word binding without a caller pending-root or source correspondence premise. -/
theorem concrete_supported
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (packet : registration.InitPacket) (handle : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State)
    (after : ActualState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup nativeAmbient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended binding, (.ok (some handle), extended) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts)) ∧
      extended.2.retained = receipts.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.1 :=
  typedAccept_supported setup nativeAmbient selected pairs publicKey challenge candidate checks packet handle before receipts after supported

end Concrete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.typedAccept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.typedAccept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.collector_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.collector_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.concrete_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.concrete_supported
