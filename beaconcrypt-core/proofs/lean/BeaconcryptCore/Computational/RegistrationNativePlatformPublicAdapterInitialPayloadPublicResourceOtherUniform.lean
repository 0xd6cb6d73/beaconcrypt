-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Actual fallback initial-payload callbacks retain their individual primitive and source allocation sampler bounds. The full saved backend, canonical World and persistent platform are kept. Each administrative source leaf has a conservative sixty-four-byte seed allowance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform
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

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

include generation signing signed kem registrationBound peerBound bytesBound packetsBound

/-- Each literal fallback callback retains the original native coin table, conservative persistent seed bill and individual external sampler allowance, including every failure history. -/
theorem other (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer query).run front)).run before).IsQueryBoundP UniformRoute
          (RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .coin (RegistrationNativeRawAdapter.kind query) +
            64 * RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .administrative (RegistrationNativeRawAdapter.kind query) +
              RegistrationNativePlatformPublicExternalCaps.cost caps (RegistrationNativeRawAdapter.kind query)) := by
  let original := (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer query).run front.1
  have coins := RegistrationNativePlatformPublicNativeCaps.handler_bound (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveBytes helper writer erased qGenerate qSign qKem generation signing signed query front.1 .coin
  have admin := RegistrationNativePlatformPublicNativeCaps.handler_bound (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveBytes helper writer erased qGenerate qSign qKem generation signing signed query front.1 .administrative
  have external := RegistrationNativePlatformPublicExternalCaps.handler_bound (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure reserveRegistration reservePeer reserveBytes reservePackets erased caps registrationBound peerBound bytesBound packetsBound query front.1
  have combined := weighted_add _ _ original _ _ coins
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ original _ admin)
  have total := weighted_add _ _ original _ _ combined
    (weighted_indicator (RegistrationNativePlatformPublicExternalLocal.IsExternal (KemSK := KemSK)) 1 original _ external)
  have bounded : Weighted (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native (n := n) (KemSK := KemSK) qSign qKem) original
      (RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .coin (RegistrationNativeRawAdapter.kind query) +
        64 * RegistrationNativePlatformPublicNativeCaps.cost qGenerate qSign qKem .administrative (RegistrationNativeRawAdapter.kind query) +
          RegistrationNativePlatformPublicExternalCaps.cost caps (RegistrationNativeRawAdapter.kind query)) := by
    convert total using 1
    · funext request
      cases request <;> rfl
    · simp only [Nat.one_mul]
  simpa only [original, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run,
    simulateQ_map, map_apply, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.program
      setup codec route wire sign seed scalar candidate provider nonces qSign qKem signed kem original _ bounded before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform.other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOtherUniform.other
