-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Every unchanged fallback frontend callback retains the actual original native hash cost plus the one-hash ordinary-record charge. The bound is derived from individual primitive sampler caps and the literal source record count; the full saved closure and dynamic platform state remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicFrontendCaps (IsRecord)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount (Ordinary)
variable {P E : Type}
variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qGenerate qSign qKem : Nat)
    (generation : mldsa.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (mldsa.sign key request).IsTotalQueryBound qSign)
    (signed : ∀ request, (sign request).IsTotalQueryBound qSign)

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

include generation signing signed

/-- The actual fallback callback keeps its original source hash table entry and separate ordinary-record allowance on every branch. -/
theorem other (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run front)).run before).IsQueryBoundP HashRoute
          (RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .hash (RegistrationNativeRawAdapter.kind query) +
            if Ordinary query then 1 else 0) := by
  let original := (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run front.1
  have native := RegistrationNativePlatformPublicNativeCaps.handler_bound (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame helper writer erased qGenerate qSign qKem generation signing signed query front.1 .hash
  have records : original.IsQueryBoundP IsRecord (if Ordinary query then 1 else 0) :=
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query front.1
  have combined := weighted_add (RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .hash)
    (fun request => if IsRecord request then 1 else 0) original _ _ native
      (weighted_indicator (spec := RegistrationNativePlatformPublicFrontend.Spec n KemSK) IsRecord 1 original _ records)
  have bounded : Weighted (fun request => RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .hash request +
      if IsRecord request then 1 else 0) original
      (RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .hash (RegistrationNativeRawAdapter.kind query) +
        if Ordinary query then 1 else 0) := by
    simpa only [Nat.one_mul] using combined
  simpa only [original, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run,
    simulateQ_map, map_apply, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.program
      setup codec route wire sign seed scalar candidate provider nonces qSign qKem signed original _ bounded before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash.other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash.other
