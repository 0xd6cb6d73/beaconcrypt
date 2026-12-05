-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem
/-! The exact attack phase of the slot client has its concrete public uniform allowance. The candidate provider cost is derived from individual primitive programs; the four capacity samplers retain actual state and all failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack
open BeaconcryptCore.Refinement
open AdaptiveCtxDynamicKnownKeys
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (attack)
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

/-- Every actual attack continuation has the derived compiler allowance, with no whole-provider or whole-client cost premise. -/
theorem attack_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveBytes erased helper writer placeholder
      bounds bit adversary previous budget t s p knownKeys nonces started world).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.UniformRoute
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign
        (RegistrationNativeEarlyProviderCosts.providerBill kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate) caps bounds budget) := by
  unfold attack
  apply (isQueryBoundP_map_iff _ _ _).mpr
  exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.compile
    setup checks (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
    source (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
      p.profile.challenge p.candidate) nonces t.2.val t.1.val view failure reserveRegistration reservePeer reserveBytes reservePackets erased
    s.val knownKeys placeholder serverKeyId bounds bit
    (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) budget (bounded _) {}
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial
      (none : RegistrationNativeKemSwitchSource.Phase), world)
    qGenerate qSign (RegistrationNativeEarlyProviderCosts.providerBill kemCaps.keygen kemCaps.encapsulate kemCaps.decapsulate)
    generation signing (RegistrationNativePrimitiveCosts.signing_bound source qSign signing started.credential)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.provider_bound setup kemCaps t.2.val
      p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    caps registrationBound peerBound bytesBound packetsBound {}

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack.attack_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformAttack.attack_bound
