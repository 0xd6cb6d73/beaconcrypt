-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds
/-! Cumulative plaintext of the existing slot decision client is bounded by its original Build/Finish count times the source payload cap. Every selected submission is charged, including aliases and nonce refusals. Prefix/startup draws and observation maps add no plaintext; no filtered client or uniqueness premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (attack afterDraws slotCore)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized free_sized)

/-- The finite cumulative allowance charges the source payload cap once for each possible selected sealing attempt. -/
def payloadBill (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : Budget) : Nat :=
  (budget.cap 4 + budget.cap 5) * RegistrationNativePlaintextPredicates.payloadCap bounds

section Client
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)


private theorem attack_sized (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder
      bounds bit adversary previous budget t s p knownKeys nonces started world).AllQueriesSatisfy (Sized Usize.max) := by
  unfold attack
  apply (isQueryBound_map_iff _ _ () _ _).mpr
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient.compile
    setup checks (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
    source (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    s.val knownKeys placeholder serverKeyId bounds bit
    (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (none : RegistrationNativeKemSwitchSource.Phase), world) {}

private theorem slot_sized :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s).AllQueriesSatisfy (Sized Usize.max) := by
  unfold slotCore
  apply allQueriesSatisfy_bind (free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _))
  intro p
  apply allQueriesSatisfy_bind (free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _))
  intro keys
  apply allQueriesSatisfy_bind (free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _))
  intro nonces
  unfold afterDraws
  apply allQueriesSatisfy_bind (free_sized _ Usize.max
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free setup wire route source ensureInit identityIndex serverKeyId _))
  rintro ⟨started, world⟩
  cases started with
  | none => trivial
  | some started =>
    exact attack_sized setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p _ nonces started.native world

/-- The exact slot client derives its full cumulative submitted-plaintext allowance from the original public budgets and actual joined Slice type. -/
theorem slot_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information)) :
    AdaptiveCtxDynamicKnownBounds.PlaintextBound
      (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t s) (payloadBill bounds budget) := by
  apply RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra.weighted_bound
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals setup checks wire route source ensureInit identityIndex serverKeyId
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded
  · apply (slot_sized setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s).mono
    intro query fits
    exact fits.trans (Nat.le_max_left _ _)

/-- The original public target observation adds no submitted plaintext to that same client. -/
theorem decision_bound
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    AdaptiveCtxDynamicKnownBounds.PlaintextBound
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w) (payloadBill bounds budget) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, AdaptiveCtxDynamicKnownBounds.PlaintextBound, isQueryBound_map_iff] using
    slot_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s bounded

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.payloadBill' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.payloadBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.slot_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.slot_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.decision_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintext.decision_bound
