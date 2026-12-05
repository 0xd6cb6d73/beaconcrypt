-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash
import BeaconcryptCore.Computational.FinitePartitionQueryBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Actual corrected initial-payload frontend callbacks have a derived public hash bill from original primitive caps and literal source paths. Build and Finish retain their original twenty/four hash envelopes; ongoing records have their separate one-hash charge. Finite typed budgets compose over the complete original frontend, persistent platform, masked dictionary and canonical World without a caller callback Frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash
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


def recordCost (tag : Fin 12) : Nat := if 8 ≤ tag.val then 1 else 0

def cost (qGenerate qSign qKem : Nat) (tag : Fin 12) : Nat :=
  RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .hash tag + recordCost tag

omit primitive in
private theorem record_cost (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    recordCost (RegistrationNativeRawAdapter.kind query) = if Ordinary query then 1 else 0 := by
  cases query with
  | inl coin => rfl
  | inr query => cases query <;> rfl

-- Keep the concrete fallback source opaque while its already-proved bill is instantiated.
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other

include generation signing signed

/-- Every complete actual typed callback has its derived native plus ordinary-record public hash bill. -/
theorem handler (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run front)).run before).IsQueryBoundP HashRoute
          (cost qGenerate qSign qKem (RegistrationNativeRawAdapter.kind query)) := by
  cases query with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, record_cost] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash.other setup codec route wire sign seed scalar candidate provider nonces checks mldsa
        selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        qGenerate qSign qKem generation signing signed (.inl coin) front before
  | inr query => cases query with
    | build handle application =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, recordCost,
        RegistrationNativeRawAdapter.kind, RegistrationNativePlatformPublicNativeCaps.cost,
        RegistrationNativePlatformNativeFrontendBills.build_cost] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.build setup codec route wire sign seed scalar candidate provider nonces qSign signed
          mldsa view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application front before
    | finish index packet =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, recordCost,
        RegistrationNativeRawAdapter.kind, RegistrationNativePlatformPublicNativeCaps.cost,
        RegistrationNativePlatformBeaconMaterialBills.finishBill, RegistrationNativePlatformBeaconMaterialBills.completeBill,
        RegistrationNativePlatformBeaconMaterialBills.recordBill, RegistrationNativePublicationCosts.hashCost,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativeCreateCosts.administrativeCost] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish setup codec route wire sign seed scalar candidate provider nonces qSign qKem signed
          mldsa selectedSlot knownKeys index packet front before
    | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, record_cost] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherHash.other setup codec route wire sign seed scalar candidate provider nonces checks mldsa
          selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          qGenerate qSign qKem generation signing signed (.inr _) front before

/-- The whole adaptive actual typed frontend and saved closure retain their finite original twelve-class public hash budget, including every failed callback. -/
theorem program (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (budget : Fin 12 → Nat)
    (bounded : ∀ tag, work.IsQueryBoundP (fun query => RegistrationNativeRawAdapter.kind query = tag) (budget tag))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run front)).run before).IsQueryBoundP HashRoute
          (∑ tag, cost qGenerate qSign qKem tag * budget tag) := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
  let close := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces
  let flat := (close.mapStateTBase inner).flattenStateT
  have steps : ∀ query state, ((flat query).run state).IsQueryBoundP HashRoute
      (cost qGenerate qSign qKem (RegistrationNativeRawAdapter.kind query)) := by
    intro query state
    simpa only [flat, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
      handler setup codec route wire sign seed scalar candidate provider nonces checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer qGenerate qSign qKem generation signing signed selectedSlot knownKeys placeholder query state.1 state.2
  have bill := FinitePartitionQueryBounds.weighted_bound RegistrationNativeRawAdapter.kind (cost qGenerate qSign qKem) budget flat HashRoute work bounded steps (front, before)
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT close inner work front before
  rw [natural]
  exact (isQueryBoundP_map_iff _ _ _).mpr bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.program
