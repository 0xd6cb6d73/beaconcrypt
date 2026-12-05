-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform
import BeaconcryptCore.Computational.FinitePartitionQueryBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The complete actual initial-payload typed frontend has a derived public uniform allowance from individual primitive and capacity samplers. Build and Finish use their literal source bills; other callbacks keep their original native, persistent-seed and external costs. Full adaptive state, failures and stopped histories remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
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
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (qGenerate qSign qKem : Nat)
    (generation : mldsa.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (mldsa.sign key request).IsTotalQueryBound qSign)
    (signed : ∀ request, (sign request).IsTotalQueryBound qSign)

variable (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (registrationBound : ∀ before, (reserveRegistration.run before).IsTotalQueryBound caps.registration)
    (peerBound : ∀ before, (reservePeer.run before).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound caps.packet)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

def cost (qGenerate qSign qKem : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (tag : Fin 12) : Nat :=
  if tag.val = 4 then 4 * RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.leafCost qSign caps.peer caps.bytes caps.packet
  else if tag.val = 5 then 12 * qKem + 236
  else RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .coin tag +
    64 * RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .administrative tag +
      RegistrationNativePlatformPublicExternalCaps.cost caps tag

-- Keep the concrete fallback source opaque while its already-proved bill is instantiated.
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other

include generation signing signed kem registrationBound peerBound bytesBound packetsBound

/-- Every complete actual callback retains a public source uniform allowance from individual sampler contracts, including all failures and component stopping. -/
theorem handler (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer selectedSlot knownKeys placeholder query).run front)).run before).IsQueryBoundP UniformRoute
          (cost qGenerate qSign qKem caps (RegistrationNativeRawAdapter.kind query)) := by
  cases query with
  | inl coin =>
    simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, RegistrationNativeRawAdapter.kind] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform.other setup codec route wire sign seed scalar candidate provider nonces checks mldsa
        selectedOwner selectedAccept publicPrekey view failure reserveRegistration reservePeer reserveBytes reservePackets erased qGenerate qSign qKem
        generation signing signed kem caps registrationBound peerBound bytesBound packetsBound (.inl coin) front before
  | inr query => cases query with
    | build handle application =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, RegistrationNativeRawAdapter.kind] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.build setup codec route wire sign seed scalar candidate provider nonces qSign qKem signed kem
          mldsa view failure reservePeer reserveBytes reservePackets erased caps.peer caps.bytes caps.packet peerBound bytesBound packetsBound
          selectedSlot knownKeys placeholder handle application front before
    | finish index packet =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, RegistrationNativeRawAdapter.kind] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish setup codec route wire sign seed scalar candidate provider nonces qSign qKem signed kem
          mldsa selectedSlot knownKeys index packet front before
    | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler, cost, RegistrationNativeRawAdapter.kind] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform.other setup codec route wire sign seed scalar candidate provider nonces checks mldsa
          selectedOwner selectedAccept publicPrekey view failure reserveRegistration reservePeer reserveBytes reservePackets erased qGenerate qSign qKem
          generation signing signed kem caps registrationBound peerBound bytesBound packetsBound (.inr _) front before

/-- Every adaptive actual typed frontend retains its original finite twelve-class source uniform allowance and complete platform/World outcome. -/
theorem program (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (budget : Fin 12 → Nat)
    (bounded : ∀ tag, work.IsQueryBoundP (fun query => RegistrationNativeRawAdapter.kind query = tag) (budget tag))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer selectedSlot knownKeys placeholder) work).run front)).run before).IsQueryBoundP UniformRoute
          (∑ tag, cost qGenerate qSign qKem caps tag * budget tag) := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer selectedSlot knownKeys placeholder
  let close := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces
  let flat := (close.mapStateTBase inner).flattenStateT
  have steps : ∀ query state, ((flat query).run state).IsQueryBoundP UniformRoute
      (cost qGenerate qSign qKem caps (RegistrationNativeRawAdapter.kind query)) := by
    intro query state
    simpa only [flat, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
      handler setup codec route wire sign seed scalar candidate provider nonces checks mldsa selectedOwner selectedAccept publicPrekey view failure
        reserveRegistration reservePeer reserveBytes reservePackets erased qGenerate qSign qKem generation signing signed kem caps
        registrationBound peerBound bytesBound packetsBound selectedSlot knownKeys placeholder query state.1 state.2
  have bill := FinitePartitionQueryBounds.weighted_bound RegistrationNativeRawAdapter.kind (cost qGenerate qSign qKem caps) budget flat UniformRoute work bounded steps (front, before)
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT close inner work front before
  rw [natural]
  exact (isQueryBoundP_map_iff _ _ _).mpr bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.program
