-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy
/-! Source-tree query bounds of the complete per-slot initial-payload client, including its original forwarded prefix draws and actual startup. These bounds do not close the separate nonce/source comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds
open BeaconcryptCore.Refinement
open AdaptiveCtxDynamicKnownKeys
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (attack afterDraws slotCore)

private theorem coins_bound {X : Type} (work : ProbComp X) (p : Spec.Domain → Prop) [DecidablePred p]
    (coin : ∀ query, ¬ p (.inl (.inl (.inl query)))) :
    (simulateQ PqxdhServerAuthCtxAmbient.coin work).IsQueryBoundP p 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ 0)
  intro query
  simp [PqxdhServerAuthCtxAmbient.coin, coin]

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

private theorem prefix_bound (q : Spec.Domain → Prop) [DecidablePred q]
    (startupBill attackBill : Nat) (coinFree : ∀ query, ¬ q (.inl (.inl (.inl query))))
    (startupBound : ∀ identity, (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client
      (n := budget.cap 4 + budget.cap 5) setup wire route source ensureInit identityIndex serverKeyId identity).IsQueryBoundP q startupBill)
    (attackBound : ∀ (p : Prefix KemSK) knownKeys nonces started world,
      (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world).IsQueryBoundP q attackBill) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP q (startupBill + attackBill) := by
  unfold slotCore
  apply (isQueryBoundP_bind (coins_bound _ q coinFree) (m := startupBill + attackBill) ?_).mono (by omega)
  intro p _
  apply (isQueryBoundP_bind (coins_bound _ q coinFree) (m := startupBill + attackBill) ?_).mono (by omega)
  intro keys _
  apply (isQueryBoundP_bind (coins_bound _ q coinFree) (m := startupBill + attackBill) ?_).mono (by omega)
  intro nonces _
  unfold afterDraws
  apply (isQueryBoundP_bind (startupBound _) (m := attackBill) ?_).mono (by omega)
  rintro ⟨started, world⟩ _
  cases started with
  | none => exact isQueryBoundP_pure _ _ _
  | some started =>
    exact attackBound p (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf keys)
      nonces started.native world

/-- The complete initialized per-slot client derives its private-call allowance from the original public Build and Finish budgets, through every source outcome. -/
theorem private_calls
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information)) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate (budget.cap 4 + budget.cap 5) := by
  apply (prefix_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate 0 (budget.cap 4 + budget.cap 5) ?_ ?_ ?_).mono (by omega)
  · intro query
    simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate]
  · intro identity
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free
      setup wire route source ensureInit identityIndex serverKeyId identity
  · intro p knownKeys nonces started world
    unfold attack
    apply (isQueryBoundP_map_iff _ _ _).mpr
    exact RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds.compile
      setup checks (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      source (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate) nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      s.val knownKeys placeholder serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) budget (bounded _) {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial
        (none : RegistrationNativeKemSwitchSource.Phase), world) {}

/-- The complete per-slot source tree counts startup and attack hashes separately. The extra startup allowance is conservative after the pure-pin migration. -/
theorem hashes
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (qGenerate qSign : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.HashRoute
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1) := by
  apply (prefix_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
    AdaptiveCtxDynamicKnownBounds.HashRoute 1
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget) ?_ ?_ ?_).mono (by omega)
  · intro query
    simp [AdaptiveCtxDynamicKnownBounds.HashRoute, AdaptiveCtxQueryBounds.SourceHash]
  · intro identity
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_hashes
      setup wire route source ensureInit identityIndex serverKeyId identity
  · intro p knownKeys nonces started world
    unfold attack
    apply (isQueryBoundP_map_iff _ _ _).mpr
    exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxHash.compile
      setup checks (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      source (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate) nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      s.val knownKeys placeholder serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) budget (bounded _) {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial
        (none : RegistrationNativeKemSwitchSource.Phase), world) qGenerate qSign 0 generation signing (by
          classical
          intro request
          unfold RegistrationNativeMldsa.owned
          split_ifs
          · exact signing _ _
          · trivial) {}

/-- Selected seals of the complete per-slot client are bounded by actual Build and Finish attempts. -/
theorem seals
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information)) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) (budget.cap 4 + budget.cap 5) := by
  apply OracleComp.IsQueryBoundP.of_imp _
    (private_calls setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded)
  intro query counted
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate]

/-- Selected raw openings retain the same finite allowance, including failed or malicious attempts. -/
theorem raw
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information)) :
    (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) (budget.cap 4 + budget.cap 5) := by
  apply OracleComp.IsQueryBoundP.of_imp _
    (private_calls setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded)
  intro query counted
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxReceive.IsRawQuery,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate]

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.private_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.private_calls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw
