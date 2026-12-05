-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup
/-! The complete slot client has an internally constructed byte-query allowance: actual challenger-prefix and table samplers, effectful startup and every adaptive native attack continuation. The only random-cost inputs are the individual primitive and capacity samplers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (attack afterDraws slotCore)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)

/-- The literal prefix/table/startup/attack bill, expressed solely in original budgets and individual sampler allowances. -/
def bill (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : Budget)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (qInit qGenerate qSign qKeygen qEncap qDecap : Nat) : Nat :=
  96 + 44 * (budget.cap 4 + budget.cap 5) + (budget.create + 1) * qKeygen + qEncap +
    (qInit + 32 + qGenerate) +
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign
      (RegistrationNativeEarlyProviderCosts.providerBill qKeygen qEncap qDecap) caps bounds budget

private theorem coins_bound {X : Type} (work : ProbComp X) (count : Nat) (bounded : work.IsTotalQueryBound count) :
    (simulateQ PqxdhServerAuthCtxAmbient.coin work).IsQueryBoundP UniformRoute count := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => True) _ work count ((isQueryBoundP_true_iff _ _).mpr bounded)
  intro query
  simp [PqxdhServerAuthCtxAmbient.coin, UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, isQueryBoundP_query_iff]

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

private theorem after_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (p : Prefix KemSK) (keys : KeyTable (budget.cap 4 + budget.cap 5)) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    (afterDraws setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
      reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s p
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf keys) nonces).IsQueryBoundP UniformRoute
      (qInit + 32 + qGenerate + RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign
        (RegistrationNativeEarlyProviderCosts.providerBill kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate) caps bounds budget) := by
  unfold afterDraws
  apply isQueryBoundP_bind
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup.client_bound setup wire route source ensureInit
      identityIndex serverKeyId _ qInit qGenerate initialization generation)
  rintro ⟨started, world⟩ _
  cases started with
  | none => exact isQueryBoundP_pure _ _ _
  | some started =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack.attack_bound
      setup checks wire route source serverKeyId view failure reserveRegistration reservePeer reserveBytes reservePackets erased placeholder bounds bit
      adversary previous budget t s kemCaps qGenerate qSign generation signing caps registrationBound peerBound bytesBound packetsBound
      bounded p _ nonces started.native world

/-- All actual prefix draws and failures are retained in the complete source uniform allowance, for every target and slot. -/
theorem slot_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information)) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveBytes
      erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP UniformRoute
      (bill bounds budget caps qInit qGenerate qSign kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate) := by
  unfold slotCore
  have afterBound := after_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure
    reserveRegistration reservePeer reserveBytes reservePackets erased placeholder bounds bit adversary previous budget t s
    kemCaps qGenerate qSign generation signing caps registrationBound peerBound bytesBound packetsBound qInit initialization bounded
  have billed := isQueryBoundP_bind
    (coins_bound _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.prefix_bound setup kemCaps budget t))
    (fun p _ => isQueryBoundP_bind
      (coins_bound _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.keys_bound (budget.cap 4 + budget.cap 5)))
      (fun keys _ => isQueryBoundP_bind
        (coins_bound _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.nonces_bound (budget.cap 4 + budget.cap 5)))
        (fun nonces _ => afterBound p keys nonces)))
  convert billed using 1
  unfold bill
  omega

/-- Applying the original target observation costs no additional source randomness. -/
theorem decision_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source ensureInit identityIndex serverKeyId
      view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder bounds bit adversary previous budget t s guess w).IsQueryBoundP
      UniformRoute (bill bounds budget caps qInit qGenerate qSign kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
    slot_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure reserveRegistration reservePeer reserveBytes reservePackets
      erased placeholder bounds bit adversary previous budget t s kemCaps qGenerate qSign generation signing caps registrationBound peerBound bytesBound packetsBound
      qInit initialization bounded

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.bill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.slot_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.slot_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.decision_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniform.decision_bound
