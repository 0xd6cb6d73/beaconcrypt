-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! The concrete key-free adaptive initial-payload client has explicit initialization bills from the unchanged public budget. These source-tree bills include failed attempts and private challenge markers, independently of ordinary record sends/receives. Public hash and external-coin bills are separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)

include bounded

/-- The complete original parser/monitor/ledger and current typed frontend consume at most the public Build-plus-Finish caps in private initial-key calls. -/
theorem typed :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)) frontBefore closeBefore).IsQueryBoundP IsPrivate
          (budget.cap 4 + budget.cap 5) := by
  apply RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.program setup codec route wire sign seed scalar candidate provider nonces
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder _ _ ?_ frontBefore closeBefore
  have bill := RegistrationNativeMaterialBudget.compile_bound setup.source.crypto wire serverKeyId bounds .P
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor) budget
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound budget bit work bounded monitor)
  rw [RegistrationNativeMaterialBudget.allowance_eq] at bill
  apply OracleComp.IsQueryBoundP.of_imp _ bill
  intro query counted
  cases query with
  | inl coin => exact counted.elim
  | inr command => cases command <;> simp_all [RegistrationNativePublicCaps.IsMaterial,
      RegistrationNativeMaterialBudget.IsMaterial, RegistrationNativeRawAdapter.kind]

/-- The actual executable selected-slot tracker adds no private query. The bound is derived internally from the original public budget, including rejected challenge attempts and every source failure branch. -/
theorem compile (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).IsQueryBoundP IsPrivate (budget.cap 4 + budget.cap 5) := by
  apply (isQueryBoundP_map_iff _ (Prod.map id Prod.fst) _).mp
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases]
  exact typed setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work budget bounded monitor frontBefore closeBefore

/-- Actual initial selected seals have a finite explicit initialization allowance even when ordinary send and receive caps are zero. -/
theorem seals (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).IsQueryBoundP
        (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) (budget.cap 4 + budget.cap 5) := by
  apply OracleComp.IsQueryBoundP.of_imp _
    (compile setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work budget bounded monitor frontBefore closeBefore tracker)
  intro query counted
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal, IsPrivate]

/-- Every honest or malicious initial selected raw opening is billed to the same explicit public initialization allowance. -/
theorem raw (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).IsQueryBoundP
        (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) (budget.cap 4 + budget.cap 5) := by
  apply OracleComp.IsQueryBoundP.of_imp _
    (compile setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work budget bounded monitor frontBefore closeBefore tracker)
  intro query counted
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxReceive.IsRawQuery, IsPrivate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.seals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.raw
