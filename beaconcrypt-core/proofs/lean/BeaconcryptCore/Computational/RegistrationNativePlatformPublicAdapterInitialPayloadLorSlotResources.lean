-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds
/-! The existing per-slot initial-payload decision and its same conventional validation reduction have complete finite resource certificates. Costs include every actual prefix, key/nonce table, effectful startup, candidate provider and adaptive source draw, then challenger internal work. Cumulative submitted plaintext is charged once per possible selected seal, including nonce-rejected repeats. No source/event/client replacement, uniqueness assumption or small-counter premise is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)

/-- The five exact validation/source/challenger bills of the same original decision client. -/
def Resources (crypto : Pqxdh.Crypto) (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : Budget)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (qInit qGenerate qSign qKeygen qEncap qDecap : Nat) : Prop :=
  AdaptiveCtxFullOutputResourceBounds.ValidationResources
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
    (AdaptiveCtxDynamicKnownKeys.decisionClient crypto client)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.bill bounds budget caps qInit qGenerate qSign qKeygen qEncap qDecap)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1)
    (budget.cap 4 + budget.cap 5) (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.payloadBill bounds budget)

section Client
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveBytes : Nat → StateT Platform ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)


local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

variable (kemCaps : RegistrationNativeKemSourceBills.Caps setup)
    (qGenerate qSign : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (registrationBound : ∀ before, (reserveRegistration.run before).IsTotalQueryBound caps.registration)
    (peerBound : ∀ before, (reservePeer.run before).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound caps.packet)

include generation signing registrationBound peerBound bytesBound packetsBound


variable (qInit : Nat) (initialization : (ensureInit.run ()).IsTotalQueryBound qInit)
include initialization


/-- The original public adversary budgets and individual primitive/capacity sampler bills derive the complete certificate at every bit, target, slot and observed event side. -/
theorem slot_resources
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    Resources setup.source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s guess w)
      bounds budget caps qInit qGenerate qSign kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate := by
  apply RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.validation_bills
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto _
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.bill bounds budget caps qInit qGenerate qSign kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1)
    (budget.cap 4 + budget.cap 5) (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.payloadBill bounds budget)
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.decision_bound
      setup checks wire route source ensureInit identityIndex serverKeyId view failure reserveRegistration reservePeer reserveBytes reservePackets erased
      placeholder bounds bit adversary previous budget t s kemCaps qGenerate qSign generation signing caps registrationBound peerBound bytesBound packetsBound
      qInit initialization bounded guess w
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s bounded
        qGenerate qSign generation signing
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s bounded
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s bounded
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.decision_bound setup checks wire route source ensureInit identityIndex serverKeyId
      view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s bounded guess w

#guard_full_output_values slot_resources includes [
  RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.validation_bills,
  AdaptiveCtxFullOutputValidation.validationReduction,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.decision_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.prefix_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.keys_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.nonces_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup.client_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.provider_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.compile,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.decision_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra.weighted_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.record,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend.program,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw]

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.Resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.Resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.slot_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.slot_resources
