-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! The actual full adaptive initial-payload CtxClient has an explicit public/source uniform allowance from its unchanged fourteen budget coordinates and individual primitive/capacity samplers. All monitor, parser, legacy ledger, frontend, selected-slot tracker, masked dictionary, platform and canonical World results remain present. Initialization sampling before the supplied states has its separate bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform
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
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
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

variable (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (registrationBound : ∀ before, (reserveRegistration.run before).IsTotalQueryBound caps.registration)
    (peerBound : ∀ before, (reservePeer.run before).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound caps.packet)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- A finite allowance in the original fourteen coordinates; unavailable ordinary test/fresh calls are proved zero by the literal interface compiler. -/
def allowance (qGenerate qSign qKem : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget) : Nat :=
  ∑ tag, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.cost qGenerate qSign qKem caps tag *
    (∑ full, PqxdhDeploymentCompileSecrecy.wrapCost bounds tag full *
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget).cap full)

include bounded generation signing signed kem registrationBound peerBound bytesBound packetsBound

/-- Complete actual initial-payload parser, monitor, original ledger, frontend and saved closure have their derived public/source uniform bill. -/
theorem typed :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer selectedSlot knownKeys placeholder
      (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)) frontBefore closeBefore).IsQueryBoundP
          AdaptiveCtxDynamicKnownBounds.UniformRoute (allowance qGenerate qSign qKem caps bounds budget) := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.program setup codec route wire sign seed scalar candidate provider nonces
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure reserveRegistration reservePeer reserveBytes reservePackets erased
    qGenerate qSign qKem generation signing signed kem caps registrationBound peerBound bytesBound packetsBound selectedSlot knownKeys placeholder
    (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))
    (fun tag => ∑ full, PqxdhDeploymentCompileSecrecy.wrapCost bounds tag full *
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget).cap full)
    (RegistrationNativeFullCompiler.compile_bound setup.source.crypto wire serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.native budget bit work bounded monitor)) frontBefore closeBefore

/-- The executable selected-slot tracker retains the same whole actual source uniform allowance on every adaptive failure and stopping history. -/
theorem compile (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).IsQueryBoundP AdaptiveCtxDynamicKnownBounds.UniformRoute
        (allowance qGenerate qSign qKem caps bounds budget) := by
  apply (isQueryBoundP_map_iff _ (Prod.map id Prod.fst) _).mp
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases]
  exact typed setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
    reserveRegistration reservePeer reserveBytes reservePackets erased selectedSlot knownKeys placeholder serverKeyId bounds bit work budget bounded monitor frontBefore closeBefore
    qGenerate qSign qKem generation signing signed kem caps registrationBound peerBound bytesBound packetsBound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.compile
