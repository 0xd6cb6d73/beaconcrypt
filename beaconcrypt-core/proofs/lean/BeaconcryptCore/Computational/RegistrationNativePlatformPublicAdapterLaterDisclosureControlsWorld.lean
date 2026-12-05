-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullOutputSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldRevealPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeerAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwnerAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo
/-! Endpoint-independent semantic controls of the archival later-disclosure proof (A-FA-27a).

These controls check that the objects the archival later-disclosure endpoint is stated over mean what they are meant to mean. None of them mentions an endpoint object (`LaterDisclosure.lorLoss`, `appLoss`, `lor_with_resources`), so they stay valid whatever form the endpoint takes. Nothing here states a security bound.

* PC1, conservative extension (`no_post_lor`, `no_post_app`). With the post client that returns `()` at once, the archival LR and APP events (`LaterDisclosureEvents.lorBroad`/`appBroad`) read through the first-phase value have exactly the distributions of the existing full-output public-adapter events (`FullOutputSecurity.lorBroad`/`appBroad`). The proof is the first-phase marginal `LaterDisclosureFirstPhase.game_marginal` after a pointwise identification of the lifted event with the first-phase decision (`lift_lor`, `lift_app`).
* PC2, the archive is the real classical reveal (`reveal_server_identity`, `reveal_beacon_fields`, `reveal_final_beacon_fields`, `reveal_classical`, `continueWith_reveal`). The disclosed set contains the Server's Ed25519 identity seed and every field (identity seed, retained prekey and one-time scalars) of every Beacon created before the run, and of every Beacon of the final objects of a normal run. Every disclosed value is an identity seed or a DH scalar, nothing else. The post client receives exactly `disclose (complete configuration.view initial output)`.
* PC3, the post bound is not vacuous (`hashClient_respects`, `post_live`). The one-query post client `hashClient m` that asks the shared BLAKE2b service for `m` respects the post caps `![0, 0, 1]`, and its run under the actual archival post interpreter at the terminal backend image is the World handler's run on the World state whose BLAKE2b cache the image keeps (`LaterDisclosureWorldReveal.post_program`, `postBackend_cache`). So a post client with a nonzero cap exists and reads the run's own cache.
* PC4, designation selects exactly the challenge key (`slotOf_known`, `slotOf_literal`, `slotOf_atom`, `reroute_none`, `reroute_some`, `route_installServer`, `route_installBeacon`, `designation_selected`, `designation_peer`, `designation_owner`). Known mode and literal keys leave the installed kernel `KernelRef.known`; an atom key below the World size installs the hidden slot of its Message. With A-FA-17's `peer_atom` and `ghost_finish_atom`, the peer install and the owner install of the selected target carry atom keys, so they install hidden slots.
* NC6, normalization (`disclose_swap`, with `ArchivalCapture.disclose_append` and `disclose_repeat`): the disclosed set does not depend on the order or multiplicity of captured entries.
* NC7, alias coalescing (`atom_alias_same_root`): after a root request on an atom key, a second root request on another atom key with the same Message returns the same root and leaves the cache unchanged, so aliases are not independent roots.

Controls index (A-FA-27 and A-FA-27a together).
* PC1-PC4, NC6, NC7: this module.
* PC5: A-FA-27b, `LaterDisclosureReachabilityControl.positive` and `LaterDisclosureReachabilityControl.both_directions` (positive probability of the broad LR eligibility event on `LaterDisclosureEvents.lorBroad` after the real classical reveal, in both directions); no fallback.
* NC1 (legacy-only rejection) and the G27-2 negative control: `var/archival-later-negative.lean`, recorded in `var/archival-later-negative-check.json`.
* Component excludes and their paired includes: `LaterDisclosureComponentGuards`. The endpoint guards (NC2-NC5 on `lor_with_resources`, `app_weighted_with_resources`, `lorLoss`, `appLoss`) stay with A-FA-27.
* NC8 (optional exclusion counterexample on the uniform-root experiment): not delivered by A-FA-27a (skipped for budget, see the A-FA-27a completion record).
* N23-2, copied-KEM registrations: covered by the A-FA-17 coverage facts, which hold for every World run including copied-KEM registrations, and by `RegistrationNativePlatformPublicAdapterTargetCoordinates.designate_peer_smallest` (the owner coordinate of a peer designation is the smallest created owner publishing the accepted PQ key). -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal Entry ClassicalSecret disclose complete fields
  beaconFields)

/-! ## PC1: conservative extension -/

section PC1Pointwise
variable {Value : Type}

/-- The broad LR event lifted to (first value, `()`) pairs is the first-phase decision of the same event on the first value. -/
theorem lift_lor (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (winning : Bool) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift (Value := Value) (Out := Unit)
        (RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget (fun p => filter (p.1.1, p.2)) (guess ∘ Prod.fst)
          winning) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision
        (RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget filter guess winning) := by
  funext publication result output
  cases result <;> rfl

/-- The APP claim event lifted to (first value, `()`) pairs is the first-phase decision of the same claim on the first value. -/
theorem lift_app (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : PqxdhDeploymentInterface.Budget) (claim : Value → Option (Nat × Pqxdh.Bytes)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift (Value := Value) (Out := Unit)
        (fun result => RegistrationNativeEvents.ceAppEvent crypto wire serverKeyId budget (claim ∘ Prod.fst)
          (result.1, (result.2, ()))) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision
        (fun result => RegistrationNativeEvents.ceAppEvent crypto wire serverKeyId budget claim (result.1, (result.2, ()))) := by
  funext publication result output
  cases result <;> rfl
end PC1Pointwise

section PC1
variable {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire

/-- PC1 (LR): with the empty post client, the archival broad LR event read through the first value is exactly the full-output public-adapter broad LR event, for both event bits. -/
theorem no_post_lor (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad (Out := Unit) configuration identityIndex
        serverKeyId rng bounds adversary (fun _ _ _ => pure ()) budget previous (fun p => filter (p.1.1, p.2))
        (guess ∘ Prod.fst) winning] =
      𝒟[RegistrationNativePlatformPublicAdapterFullOutputSecurity.lorBroad configuration identityIndex serverKeyId rng bounds
        adversary budget previous filter guess winning] := by
  have marginal := RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal configuration identityIndex
    serverKeyId rng bounds adversary
    (fun _ _ _ => (pure () : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Unit)) budget previous
    (RegistrationNativeLorCoverage.broad setup.source.crypto canonical serverKeyId budget filter guess winning)
  rw [← lift_lor] at marginal
  exact marginal

/-- PC1 (APP): with the empty post client, the archival APP claim event read through the first value is exactly the full-output public-adapter APP claim event. -/
theorem no_post_app (claim : Value → Option (Nat × Pqxdh.Bytes)) :
    𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad (Out := Unit) configuration identityIndex
        serverKeyId rng bounds adversary (fun _ _ _ => pure ()) budget previous (claim ∘ Prod.fst)] =
      𝒟[RegistrationNativePlatformPublicAdapterFullOutputSecurity.appBroad configuration identityIndex serverKeyId rng bounds
        adversary budget previous claim] := by
  have marginal := RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal configuration identityIndex
    serverKeyId rng bounds adversary
    (fun _ _ _ => (pure () : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Unit)) budget previous
    (fun result => RegistrationNativeEvents.ceAppEvent setup.source.crypto canonical serverKeyId budget claim
      (result.1, (result.2, ())))
  rw [← lift_app] at marginal
  exact marginal

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- PC2 hand-off: the archival continuation runs the post client on the first reply and exactly the disclosed set of the complete archive, `disclose (complete configuration.view initial output)`, from the terminal backend and platform. -/
theorem continueWith_reveal {n : Nat} {Out : Type}
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (output : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Value × RegistrationNativeLedger.State))
    (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    RegistrationNativePlatformPublicAdapterArchivalExecution.continueWith configuration created initial output second =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
        configuration.agreement.representation created RegistrationNativePlatformMldsaProgram.coins)
        (second (RegistrationNativePlatformPublicAdapterArchivalExecution.firstReply output)
          (disclose (complete configuration.view initial output)))).run (output.2.1, output.2.2.1) := rfl
end PC1

/-! ## PC2: the archive is the real classical reveal -/

section PC2
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P A : Type} {source : RegistrationNativeMldsa.Source}

/-- Every field of a Beacon created in some objects is in the boundary enumeration of those objects. -/
theorem mem_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) (owner : Nat)
    (value : beaconcrypt_public_wrapper.beacon.Beacon) (below : owner < objects.nextOwner)
    (stored : objects.beacons owner = some value) (e : Entry) (member : e ∈ beaconFields view owner value) :
    e ∈ fields view objects := by
  unfold fields
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨owner, List.mem_range.mpr below, ?_⟩
  simp only [stored]
  exact member

/-- PC2: the disclosed set contains the Server's Ed25519 identity seed of the startup objects, whatever the outcome. -/
theorem reveal_server_identity (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (initial : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) :
    ((.serverIdentity, .identity (view.edSecret (platform.arcView initial.server.identity).identity_key.secret_key)) : Entry) ∈
      disclose (complete view initial result) := by
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  apply List.mem_append_left
  unfold fields
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- PC2: every field of every Beacon created before the run is disclosed, whatever the outcome. -/
theorem reveal_beacon_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (initial : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) (owner : Nat)
    (value : beaconcrypt_public_wrapper.beacon.Beacon) :
    owner < initial.nextOwner → initial.beacons owner = some value →
      ∀ e ∈ beaconFields view owner value, e ∈ disclose (complete view initial result) := by
  intro below stored e member
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  apply List.mem_append_left
  exact mem_fields view initial owner value below stored e member

/-- PC2, final objects: on a normal run every field of every Beacon of the final objects is disclosed. -/
theorem reveal_final_beacon_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (initial : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) (answer : A)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) (owner : Nat)
    (value : beaconcrypt_public_wrapper.beacon.Beacon) :
    result.1 = .ok (answer, objects) → owner < objects.nextOwner → objects.beacons owner = some value →
      ∀ e ∈ beaconFields view owner value, e ∈ disclose (complete view initial result) := by
  intro normal below stored e member
  apply List.mem_toFinset.mpr
  apply List.mem_append_right
  rw [normal]
  exact mem_fields view objects owner value below stored e member

omit material platform ed in
/-- PC2: every disclosed value is an Ed25519 identity seed or a DH scalar; no other secret kind can be revealed. -/
theorem reveal_classical : ∀ (r : Reveal) (e : Entry), e ∈ r → (∃ s, e.2 = .identity s) ∨ (∃ x, e.2 = .dh x) := by
  intro _ e _
  rcases e with ⟨_, secret⟩
  cases secret with
  | identity s => exact Or.inl ⟨s, rfl⟩
  | dh x => exact Or.inr ⟨x, rfl⟩
end PC2

/-! ## PC3: a live post client -/

section PC3
open RegistrationNativePlatformPublicAdapterArchivalPost (Spec)
variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I}

/-- The one-query post client asking the shared BLAKE2b service for `m`. -/
def hashClient (m : Pqxdh.Bytes) : OracleComp Spec CtxRomAuth.CtxDigest :=
  liftM (Spec.query (.inr (.hash m)))

/-- The hash client makes one hash query and no coin or HMAC query, so it respects the post caps `![0, 0, 1]`. -/
theorem hashClient_respects (m : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects ![0, 0, 1] (hashClient m) := by
  intro kind
  rw [hashClient, OracleComp.isQueryBoundP_query_iff]
  intro same
  subst same
  simp [RegistrationNativePlatformPublicAdapterArchivalPostBounds.queryClass]

/-- PC3: the hash client respects nonzero post caps, its run under the actual archival post interpreter at the terminal backend image is the World handler's run on the World state, and the image keeps that World state's BLAKE2b cache. -/
theorem post_live (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (m : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects ![0, 0, 1] (hashClient m) ∧
      ∀ (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK) (previous : P)
        (world : PqxdhRecordLiftWorld.State n),
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
            RegistrationNativePlatformMldsaProgram.coins) (hashClient m)).run
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous world) =
          Prod.map id (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous) <$>
            (simulateQ (PqxdhRecordLiftWorld.handler setup codec route)
              (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac)
                (hashClient m))).run world ∧
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous world).1.world.primitive.2 =
          world.primitive.2 :=
  ⟨hashClient_respects m, fun auxiliary pool previous world =>
    ⟨(RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_program setup checks representation created codec
        route auxiliary pool previous (hashClient m) world).symm,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend_cache auxiliary pool previous world⟩⟩
end PC3

/-! ## PC4: designation from the World definitions -/

section PC4
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf reroute route atomMessages)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open PqxdhRecordLiftInterface (KernelRef Slot EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Known mode never selects a slot. -/
theorem slotOf_known (e : State n mlSource KemSK P) (key : Key) : slotOf false e key = none := rfl

/-- A literal key never gets a slot. -/
theorem slotOf_literal (e : State n mlSource KemSK P) (key : Key) (value : PqxdhKemIndCca.MlKemSharedSecret)
    (literal : key.word = .literal value) : slotOf true e key = none := by
  simp only [slotOf, literal]

/-- In hidden mode an atom key whose Message position among the distinct received atom Messages is below the World size gets exactly that slot. -/
theorem slotOf_atom (e : State n mlSource KemSK P) (key : Key) (atom : key.word = .atom)
    (bounded : (atomMessages e.inFlight.reverse).eraseDups.idxOf (message key) < n) :
    slotOf true e key = some ⟨(atomMessages e.inFlight.reverse).eraseDups.idxOf (message key), bounded⟩ := by
  simp only [slotOf, atom, bounded, ↓reduceDIte]

/-- Without a slot a concrete kernel stays known. -/
theorem reroute_none (kernel : ratchet.concrete.ConcreteRatchetKernel) : reroute (n := n) none (.known kernel) = .known kernel := rfl

/-- With a slot a concrete kernel becomes that hidden slot. -/
theorem reroute_some (slot : Slot n) (kernel : ratchet.concrete.ConcreteRatchetKernel) :
    reroute (some slot) (.known kernel) = .hidden slot := rfl

/-- A Server installation request is emitted with its kernel passed through `reroute`. -/
theorem route_installServer (slot : Option (Slot n)) (keyId : Std.U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : KernelRef n) :
    route slot (.inr (.installServer keyId binding kernel)) =
      (EnvEffects n).query (.inr (.installServer keyId binding (reroute slot kernel))) := rfl

/-- A Beacon installation request is emitted with its kernel passed through `reroute`. -/
theorem route_installBeacon (slot : Option (Slot n)) (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : KernelRef n) :
    route slot (.inr (.installBeacon owner shell kernel)) =
      (EnvEffects n).query (.inr (.installBeacon owner shell (reroute slot kernel))) := rfl

/-- PC4: in known mode and for literal keys an installation keeps its concrete kernel; in hidden mode an atom key below the World size installs the hidden slot of its Message. -/
theorem designation_selected (e : State n mlSource KemSK P) (key : Key) (kernel : ratchet.concrete.ConcreteRatchetKernel) :
    reroute (slotOf false e key) (.known kernel) = .known kernel ∧
      (∀ value, key.word = .literal value → reroute (slotOf true e key) (.known kernel) = .known kernel) ∧
      (key.word = .atom → ∀ bounded : (atomMessages e.inFlight.reverse).eraseDups.idxOf (message key) < n,
        reroute (slotOf true e key) (.known kernel) =
          .hidden ⟨(atomMessages e.inFlight.reverse).eraseDups.idxOf (message key), bounded⟩) :=
  ⟨rfl, fun value literal => by rw [slotOf_literal e key value literal]; rfl,
    fun atom bounded => by rw [slotOf_atom e key atom bounded]; rfl⟩

section Peer
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)

/-- PC4 with A-FA-17's `peer_atom`: the most recent peer install of the selected target's Build carries an atom key, so at any entry state where its Message position is below the World size it installs the hidden slot. -/
theorem designation_peer (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (transcript : List RegistrationNativeInterface.Entry) (e : State n mlSource KemSK P) (log : Log n) (w : World n)
    (token : TokenInv selectedAccept publicKey challenge crypto verify transcript e log) (peer : PeerBridge transcript log w)
    (session : Nat) (payload : Option Pqxdh.Bytes) (response : PqxdhServerRegistrationPublication.Response)
    (built : BuildEntry transcript session payload response) (index : Nat) (raw : Pqxdh.Bytes)
    (accepted : AcceptEntry transcript index raw session) (ordinal : parsedCount (transcript.take index) = selectedAccept)
    (keyed : ∀ packet authenticated, RegistrationNativeWire.readInit canonWire raw = some packet →
      Authenticates (n := n) crypto verify packet authenticated →
      RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey) :
    ∃ install, log.find? (fun install => decide (install.handle = .peer response.keyId)) = some install ∧
      install ∈ log ∧ ∀ (e' : State n mlSource KemSK P) (kernel : ratchet.concrete.ConcreteRatchetKernel)
        (bounded : (atomMessages e'.inFlight.reverse).eraseDups.idxOf (message install.key) < n),
        reroute (slotOf true e' install.key) (.known kernel) =
          .hidden ⟨(atomMessages e'.inFlight.reverse).eraseDups.idxOf (message install.key), bounded⟩ := by
  obtain ⟨install, found, member, atom⟩ := peer_atom selectedAccept publicKey challenge crypto verify transcript e log w token
    peer session payload response built index raw accepted ordinal keyed
  exact ⟨install, found, member, fun e' kernel bounded => (designation_selected e' install.key kernel).2.2 atom bounded⟩
end Peer

section Owner
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (agreementBeacon)
variable {ι : Type} {base : OracleSpec ι}

/-- PC4 with A-FA-17's `ghost_finish_atom`: a decorated Finish either logs nothing and returns no plaintext, or logs the owner install of a ready reference which, when the stored owner's KEM handle is the selected one and the packet carries the challenge ciphertext, installs the hidden slot of its Message wherever that position is below the World size. -/
theorem designation_owner (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostFinish setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index
      packet).run s),
      (y.2.2 = s.2 ∧ ∀ bytes, y.1 ≠ .ok (some bytes)) ∨
        ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
          y.2.2 = ⟨.owner index, ready.reference, slotOf true mid ready.reference⟩ :: s.2 ∧
          ∀ owner, s.1.beacons[index]? = some owner → owner.kemHandle = selected →
            ∀ value, packet = some value →
              value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge →
                ∀ (kernel : ratchet.concrete.ConcreteRatchetKernel)
                  (bounded : (atomMessages mid.inFlight.reverse).eraseDups.idxOf (message ready.reference) < n),
                  reroute (slotOf true mid ready.reference) (.known kernel) =
                    .hidden ⟨(atomMessages mid.inFlight.reverse).eraseDups.idxOf (message ready.reference), bounded⟩ := by
  intro y supported
  rcases ghost_finish_atom setup selected pairs publicKey challenge exposed wire index packet s y supported with
    ⟨-, quiet | ⟨-, -, ready, mid, logged, atom⟩⟩
  · exact Or.inl quiet
  · exact Or.inr ⟨ready, mid, logged, fun owner stored handle value supplied cipher kernel bounded =>
      (designation_selected mid ready.reference kernel).2.2 (atom owner stored handle value supplied cipher) bounded⟩
end Owner
end PC4

/-! ## NC6 and NC7 -/

/-- NC6: the disclosed set does not depend on the order of two archive parts. -/
theorem disclose_swap (a b : Archive) : disclose (a ++ b) = disclose (b ++ a) := by
  simp only [disclose, List.toFinset_append, Finset.union_comm]

section NC7
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (root message)

/-- NC7: after any root request on an atom key, a root request on an atom key with the same Message returns the same root and leaves the cache unchanged. -/
theorem atom_alias_same_root (hmac : PqxdhSecretInputKdf.HmacSha512) (first second : Key) (atomFirst : first.word = .atom)
    (atomSecond : second.word = .atom) (aliased : message first = message second)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) (answer)
    (supported : answer ∈ support ((root hmac first).run cache)) :
    (root hmac second).run answer.2 = pure answer := by
  have known := RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_known hmac first cache answer
    supported
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Known at known
  rw [atomFirst] at known
  obtain ⟨original, cached, same⟩ := known
  rw [aliased] at cached
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit hmac second atomSecond answer.2 original
    cached, ← same]
end NC7

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.lift_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.lift_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.lift_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.lift_app

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_app

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.continueWith_reveal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.continueWith_reveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.mem_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.mem_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_server_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_server_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_beacon_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_beacon_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_final_beacon_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_final_beacon_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_classical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reveal_classical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient_respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.post_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.post_live

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.slotOf_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reroute_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reroute_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reroute_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.reroute_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.route_installServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.route_installServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.route_installBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.route_installBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_peer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_peer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.designation_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.disclose_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.disclose_swap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.atom_alias_same_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.atom_alias_same_root
