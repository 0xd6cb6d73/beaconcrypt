-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! Nonce reuse in the per-slot game implies two nonoverlapping selected demand/seal pairs at one selected full input.

`LorNonceGap` bounds the distance between the unfiltered and the nonce-checked per-slot CTX games by the probability that the unfiltered challenger raises its nonce-reuse flag. This module characterises every supported run in which that flag is raised.

`loggedCore` is the per-slot client `LorSlotClient.slotCore` with a private event log (frontend material demands with their replies, and selected seal requests) inside its slot tracker, returned together with the challenger prefix; erasing it gives back `slotCore` exactly (`core_erases`). The forwarded coin draws and the key-free startup issue no selected seal, so the attacker phase starts from a clear challenger (`LorNonceSessionsChallenger.unfiltered_free`, `PublicOnly.coins`, `LorStartupClient.private_free`).

`bad_repeated` states that every supported unfiltered run of `loggedCore` that raises the flag reached the attacker phase, and its private log satisfies `LorNonceSessionsBlocks.Repeated`: two nonoverlapping event blocks each contain a material demand whose reply is the hidden reference of selected slot `s`, immediately followed by a selected seal; both demands evaluate, under the drawn identity seed and static scalar, to the same literal full key-schedule input bytes, and these bytes are candidate-selected for the drawn KEM candidate. The block decomposition has existential Build tags. The returned event log retains neither the actual typed callback sequence nor session handles, so this conclusion does not establish correspondence with actual callback tags or inequality of handles. `bad_sessions` transfers the same event-log conclusion to every supported flag-raising run of `slotCore` itself. Both are support statements over the complete adaptive execution and cover every refusal and failure branch, including failures after the seal. There is no premise beyond the definitions of the per-slot game. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (Outcome knownOf attack afterDraws slotCore)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks (Repeated loggedCompile)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)

/-- The private record of the per-slot client: the challenger prefix and the event log, after a successful startup. -/
abbrev Record (KemSK : Type) (budget : Budget) := Option (Prefix KemSK × List (Event (budget.cap 4 + budget.cap 5)))


/-- The initial source has no used selected nonce. -/
theorem initial_fresh : initialSource.selected.1.usedNonces = [] := rfl

/-- A seal-free program keeps a clear unfiltered challenger clear. -/
private theorem clear_free {X : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec X)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.SealClass 0)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) (clear : state.2 = false) (fresh : state.1.selected.1.usedNonces = [])
    (result : X × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run state)) :
    result.2.2 = false ∧ result.2.1.selected.1.usedNonces = [] := by
  have kept := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free decode crypto key work bounded state result supported
  exact ⟨kept.1.trans clear, kept.2.trans fresh⟩

/-- Forwarded coin draws issue no selected seal. -/
private theorem coins_free {X : Type} (work : ProbComp X) :
    (simulateQ PqxdhServerAuthCtxAmbient.coin work).IsQueryBoundP RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.SealClass 0 :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins work).of_imp
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private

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

/-- The attacker phase of the per-slot client with the private event log, which it returns with the challenger prefix. -/
noncomputable def loggedAttack (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget × Record KemSK budget) :=
  (fun result => (some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
      ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1, result.2.2), some (p, result.2.1.2))) <$>
    loggedCompile setup checks (RegistrationNativeWire.ledgerCodec wire)
      route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
      (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate)
      nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      s.val knownKeys placeholder serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase), world) {}

/-- The per-slot client after its draws, with the private record. -/
noncomputable def loggedAfterDraws (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget × Record KemSK budget) := do
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  match initialized.1 with
  | none => pure (none, none)
  | some started =>
    loggedAttack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started.native
      initialized.2

/-- The per-slot client `slotCore` with the private event log inside its slot tracker. -/
noncomputable def loggedCore : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget × Record KemSK budget) := do
  let p ← simulateQ PqxdhServerAuthCtxAmbient.coin (draw setup budget t)
  let keys ← simulateQ PqxdhServerAuthCtxAmbient.coin ($ᵗ KeyTable (budget.cap 4 + budget.cap 5))
  let nonces ← simulateQ PqxdhServerAuthCtxAmbient.coin ($ᵗ NonceTable (budget.cap 4 + budget.cap 5))
  loggedAfterDraws setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
    reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p (knownOf keys) nonces

private theorem attack_erases (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    Prod.fst <$> loggedAttack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world =
    attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world := by
  unfold loggedAttack attack
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.compile_erases, Functor.map_map, Functor.map_map]
  rfl

/-- Erasing the private record gives back the per-slot client exactly. -/
theorem core_erases :
    Prod.fst <$> loggedCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s =
    slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s := by
  unfold loggedCore slotCore
  simp only [map_bind]
  refine bind_congr fun p => bind_congr fun keys => bind_congr fun nonces => ?_
  unfold loggedAfterDraws afterDraws
  simp only [map_bind]
  refine bind_congr fun initialized => ?_
  cases initialized.1 with
  | none => simp only [map_pure]
  | some started =>
    exact attack_erases setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _ _ _ _ _

/-- Every supported unfiltered run of the logged per-slot client that raises the nonce-reuse flag has a repeated selected Build demand at slot `s` in its private log. -/
theorem bad_repeated (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (result : (Outcome A budget × Record KemSK budget) × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (loggedCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
      (initialSource, false)))
    (bad : result.2.2 = true) :
    ∃ p log, result.1.2 = some (p, log) ∧
      Repeated s.val (RegistrationNativeRelatedFamily.input setup.joint setup.dh p.seed p.scalar)
        (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))) p.candidate log := by
  unfold loggedCore at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨drawn, drew, keysDrawn, keyed, noncesDrawn, nonced, rest⟩ := supported
  have first := clear_free decode crypto key _ (coins_free _) _ rfl initial_fresh drawn drew
  have second := clear_free decode crypto key _ (coins_free _) _ first.1 first.2 keysDrawn keyed
  have third := clear_free decode crypto key _ (coins_free _) _ second.1 second.2 noncesDrawn nonced
  unfold loggedAfterDraws at rest
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
  obtain ⟨started, starting, rest⟩ := rest
  have fourth := clear_free decode crypto key _
    ((RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free (n := budget.cap 4 + budget.cap 5) setup wire
      route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys drawn.1.seed)).of_imp
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private) _ third.1 third.2 started starting
  rcases started with ⟨⟨_ | server, world⟩, state⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    subst rest
    rw [fourth.1] at bad
    cases bad
  · simp only [loggedAttack, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at rest
    obtain ⟨inner, reached, rfl⟩ := rest
    refine ⟨drawn.1, _, rfl, ?_⟩
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.repeated setup checks _ route
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source _ drawn.1.seed drawn.1.scalar drawn.1.candidate _
      noncesDrawn.1 t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer s.val
      (knownOf keysDrawn.1) placeholder serverKeyId bounds bit _ {} _ _ decode crypto key {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots_initial _ _ _) state fourth.1 fourth.2 inner reached bad

/-- Every supported unfiltered run of the per-slot client `slotCore` that raises the nonce-reuse flag is the erasure of a supported logged run with a repeated selected Build demand at slot `s`. -/
theorem bad_sessions (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (result : Outcome A budget × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
      (initialSource, false)))
    (bad : result.2.2 = true) :
    ∃ logged ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (loggedCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
      (initialSource, false)),
      logged.1.1 = result.1 ∧ logged.2 = result.2 ∧ ∃ p log, logged.1.2 = some (p, log) ∧
        Repeated s.val (RegistrationNativeRelatedFamily.input setup.joint setup.dh p.seed p.scalar)
          (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))) p.candidate log := by
  rw [← core_erases, simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨logged, member, rfl⟩ := supported
  exact ⟨logged, member, rfl, rfl, bad_repeated setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s decode crypto key
    logged member bad⟩

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.Record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.Record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.initial_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.initial_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedAttack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedAttack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedAfterDraws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedAfterDraws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.loggedCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.core_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.core_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.bad_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.bad_repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.bad_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessions.bad_sessions
