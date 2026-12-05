-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! The actual initial-payload monitor, parser, legacy ledger, public frontend, selected-slot tracker, saved material dictionary and canonical World inherit a derived whole-prefix public hash envelope from the original fourteen public budgets and individual primitive sampler caps. The theorem counts the literal client query tree, including failures, rather than an effect counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash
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

variable (qGenerate qSign qKem : Nat)
    (generation : source.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (signed : ∀ request, (sign request).IsTotalQueryBound qSign)

include bounded generation signing signed qKem

/-- The complete actual initial-payload frontend retains its public hash bill through the original parser, monitor and legacy ledger. -/
theorem typed :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)) frontBefore closeBefore).IsQueryBoundP
          AdaptiveCtxDynamicKnownBounds.HashRoute
          (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget) := by
  have bill := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.program setup codec route wire sign seed scalar candidate provider nonces
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    qGenerate qSign qKem generation signing signed selectedSlot knownKeys placeholder
    (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))
    (fun tag => ∑ full, PqxdhDeploymentCompileSecrecy.wrapCost bounds tag full *
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget).cap full)
    (RegistrationNativeFullCompiler.compile_bound setup.source.crypto wire serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.native budget bit work bounded monitor)) frontBefore closeBefore
  exact bill.mono (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.le_envelope qGenerate qSign qKem bounds budget)

/-- The actual executable selected-slot tracker preserves the same source-tree public hash bound and all private tracking outcomes. -/
theorem compile (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).IsQueryBoundP AdaptiveCtxDynamicKnownBounds.HashRoute
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget) := by
  apply (isQueryBoundP_map_iff _ (Prod.map id Prod.fst) _).mp
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases]
  exact typed setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work budget bounded monitor frontBefore closeBefore
    qGenerate qSign qKem generation signing signed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash.compile
