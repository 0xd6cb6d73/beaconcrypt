-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridge
/-! Record World peer table facts for the Bridge invariant (A-FA-17 step V3, fact F1).

`PeerSet w k` says that the record World `w` has an installed Server peer at key ID `k`; it is exactly the answer of the `.peerPresent k` capability. No World request removes a peer: the capabilities only add peers (`installServer` updates a vacant key ID to `some`), the Server record step only rewrites present peers (`putPeer`), and every other request leaves the Server untouched (`effects_mono`, `world_mono`). Hence every EnvEffects program and every World program only grows the peer table (`effects_run_mono`, `world_run_mono`). An `installServer k` request answered `true` finds `k` vacant and leaves it installed (`install_fresh`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)

variable {n : Nat}

/-- The record World has an installed Server peer at a key ID (the `.peerPresent` answer). -/
def PeerSet (w : World n) (keyId : U64) : Prop :=
  (w.server.bind fun server => server.records.server.peers keyId).isSome = true

/-- The peer table only grows from one World state to another. -/
def PeerMono (w w' : World n) : Prop := ∀ keyId, PeerSet w keyId → PeerSet w' keyId

theorem peerMono_refl (w : World n) : PeerMono w w := fun _ present => present

theorem peerMono_trans (a b c : World n) (first : PeerMono a b) (second : PeerMono b c) : PeerMono a c :=
  fun keyId present => second keyId (first keyId present)

theorem peerMono_of_server (w w' : World n) (same : w'.server = w.server) : PeerMono w w' := by
  intro keyId present
  unfold PeerSet at present ⊢
  rw [same]
  exact present

theorem sampled_server {Y : Type} (work : ProbComp Y) (w : World n) (y : Y × World n)
    (hy : y ∈ support ((PqxdhRecordLiftWorld.sampled work).run w)) : y.2.server = w.server := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at hy
  obtain ⟨r, -, rfl⟩ := hy
  rfl

theorem resolve_server (role : PqxdhRecordLiftInterface.Role) (ref : PqxdhRecordLiftInterface.KernelRef n) (w : World n)
    (y : ratchet.concrete.ConcreteRatchetKernel × World n) (hy : y ∈ support ((PqxdhRecordLiftWorld.resolve role ref).run w)) :
    y.2.server = w.server := by
  cases ref with
  | known known =>
      simp only [PqxdhRecordLiftWorld.resolve, StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      rfl
  | hidden slot =>
      simp only [PqxdhRecordLiftWorld.resolve, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      exact sampled_server _ w r hr

theorem markUsed_server (w : World n) (role : PqxdhRecordLiftInterface.Role) (ref : PqxdhRecordLiftInterface.KernelRef n) :
    (PqxdhRecordLiftWorld.markUsed w role ref).server = w.server := by
  cases ref <;> rfl

/-- Every capability only grows the peer table. -/
theorem capability_mono (request : PqxdhRecordLiftInterface.Capability n) (w : World n)
    (y : (PqxdhRecordLiftInterface.CapabilitySpec n).Range request × World n)
    (hy : y ∈ support ((PqxdhRecordLiftWorld.capability request).run w)) : PeerMono w y.2 := by
  cases request with
  | peerPresent keyId =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at hy
      subst hy
      exact peerMono_refl w
  | ownerPresent owner =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at hy
      subst hy
      exact peerMono_refl w
  | appendOwner keyId pin phase =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at hy
      subst hy
      exact peerMono_of_server _ _ rfl
  | advanceOwner owner phase =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run] at hy
      split at hy
      · split at hy
        · simp only [mem_support_pure_iff] at hy
          subst hy
          exact peerMono_of_server _ _ rfl
        · simp only [mem_support_pure_iff] at hy
          subst hy
          exact peerMono_refl w
      · simp only [mem_support_pure_iff] at hy
        subst hy
        exact peerMono_refl w
  | installServer keyId identity ref =>
      simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installServer, StateT.run] at hy
      split at hy
      · simp only [mem_support_pure_iff] at hy
        subst hy
        exact peerMono_refl w
      · rename_i server found
        split at hy
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
          obtain ⟨resolved, -, rfl⟩ := hy
          intro k present
          unfold PeerSet at present ⊢
          rw [found] at present
          simp only [Option.bind_some] at present ⊢
          by_cases same : k = keyId
          · subst same
            simp only [Function.update_self, Option.isSome_some]
          · rw [Function.update_of_ne same]
            exact present
        · simp only [mem_support_pure_iff] at hy
          subst hy
          exact peerMono_refl w
  | installBeacon owner shell ref =>
      simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installBeacon, StateT.run] at hy
      split at hy
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
        obtain ⟨resolved, hr, rfl⟩ := hy
        apply peerMono_of_server
        change (PqxdhRecordLiftWorld.markUsed resolved.2 .beacon ref).server = w.server
        rw [markUsed_server]
        exact resolve_server _ _ w resolved hr
      · simp only [mem_support_pure_iff] at hy
        subst hy
        exact peerMono_refl w
  | hash bytes =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      apply peerMono_of_server
      exact sampled_server _ w r hr

/-- Every EnvEffects request only grows the peer table. -/
theorem effects_mono (query : (EnvEffects n).Domain) (w : World n) (y : (EnvEffects n).Range query × World n)
    (hy : y ∈ support ((PqxdhRecordLiftWorld.effects query).run w)) : PeerMono w y.2 := by
  rcases query with coin | request
  · have same := sampled_server _ _ y hy
    exact peerMono_of_server _ _ (same.trans rfl)
  · have grown := capability_mono request _ y hy
    exact peerMono_trans _ _ _ (peerMono_of_server _ _ rfl) grown

/-- Every EnvEffects program, run against the record World, only grows the peer table. -/
theorem effects_run_mono {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) (y : α × World n)
    (hy : y ∈ support ((simulateQ PqxdhRecordLiftWorld.effects work).run w)) : PeerMono w y.2 :=
  simulateQ_run_preserves_inv_of_query PqxdhRecordLiftWorld.effects (fun w' => PeerMono w w')
    (fun query s held z hz => peerMono_trans _ _ _ held (effects_mono query s z hz)) work w (peerMono_refl w) y hy

/-- An `installServer` request answered `true` finds its key ID vacant and leaves it installed. -/
theorem install_fresh (keyId : U64) (identity : PqxdhRecordLiftInterface.PeerBinding)
    (ref : PqxdhRecordLiftInterface.KernelRef n) (w : World n) (y : Bool × World n)
    (hy : y ∈ support ((PqxdhRecordLiftWorld.effects (.inr (.installServer keyId identity ref))).run w))
    (accepted : y.1 = true) : ¬ PeerSet w keyId ∧ PeerSet y.2 keyId := by
  change y ∈ support ((PqxdhRecordLiftWorld.installServer keyId identity ref).run
    (PqxdhRecordLiftWorld.chargeEffect (.inr (.installServer keyId identity ref)) w)) at hy
  simp only [PqxdhRecordLiftWorld.installServer, StateT.run] at hy
  split at hy
  · simp only [mem_support_pure_iff] at hy
    subst hy
    cases accepted
  · rename_i server found
    have found' : w.server = some server := found
    split at hy
    · rename_i vacant
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
      obtain ⟨resolved, -, rfl⟩ := hy
      refine ⟨?_, ?_⟩
      · unfold PeerSet
        rw [found']
        simp only [Option.bind_some, vacant.1, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
      · unfold PeerSet
        simp only [Option.bind_some, Function.update_self, Option.isSome_some]
    · simp only [mem_support_pure_iff] at hy
      subst hy
      cases accepted

/-- The Server record routing handler only rewrites present peers. -/
theorem routing_mono {Metadata PeerMetadata : Type} (associatedData : PeerMetadata → Pqxdh.Bytes)
    (sender : Metadata → U64) (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (st : MldsaServerRouting.ServerState Metadata PeerMetadata)
    (y : RawCtxServerMixed.SourceSpec.Range query × MldsaServerRouting.ServerState Metadata PeerMetadata)
    (hy : y ∈ support ((MldsaServerRouting.handler associatedData sender route decode query).run st))
    (keyId : U64) (present : (st.server.peers keyId).isSome = true) : (y.2.server.peers keyId).isSome = true := by
  have put : ∀ (server : RawCtxServerRouting.Server Metadata PeerMetadata) kid peer kernel,
      (server.peers keyId).isSome = true →
        ((RawCtxServerRouting.putPeer server kid peer kernel).peers keyId).isSome = true := by
    intro server kid peer kernel had
    simp only [RawCtxServerRouting.putPeer]
    by_cases same : keyId = kid
    · subst same
      simp only [Function.update_self, Option.isSome_some]
    · rw [Function.update_of_ne same]
      exact had
  rcases query with ⟨plaintext, kid⟩ | raw
  · simp only [MldsaServerRouting.handler, MldsaServerRouting.send, StateT.run] at hy
    split at hy
    · simp only [mem_support_pure_iff] at hy
      subst hy
      exact present
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
      obtain ⟨r, -, rfl⟩ := hy
      exact put _ _ _ _ present
  · simp only [MldsaServerRouting.handler, MldsaServerRouting.receive, StateT.run] at hy
    split at hy
    · simp only [mem_support_pure_iff] at hy
      subst hy
      exact present
    · split at hy
      · simp only [mem_support_pure_iff] at hy
        subst hy
        exact present
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
        obtain ⟨r, -, rfl⟩ := hy
        exact put _ _ _ _ present

/-- Every World request only grows the peer table. -/
theorem world_mono {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) (w : World n)
    (y : (WorldSpec n).Range query × World n)
    (hy : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route
      query).run w)) : PeerMono w y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl,
    CborRecordWorldSimulation.guarded, StateT.run] at hy
  split at hy
  · simp only [mem_support_pure_iff] at hy
    subst hy
    exact peerMono_refl w
  · rcases query with created | effect | record | ⟨owner, record⟩
    · simp only [PqxdhRecordLiftWorld.handler, PqxdhRecordLiftWorld.initializeServer] at hy
      split at hy
      · simp only [mem_support_pure_iff] at hy
        subst hy
        exact peerMono_refl w
      · rename_i vacant
        simp only [mem_support_pure_iff] at hy
        subst hy
        intro keyId present
        unfold PeerSet at present
        rw [vacant] at present
        cases present
    · exact effects_mono effect w y hy
    · have serverStep : ∀ (q : RawCtxServerMixed.SourceSpec.Domain)
          (z : RawCtxServerMixed.SourceSpec.Range q × World n),
          z ∈ support ((PqxdhRecordLiftWorld.serverStep setup (CborRawCanonicalBuild.canonical codec) route q).run w) →
            PeerMono w z.2 := by
        intro q z hz
        simp only [PqxdhRecordLiftWorld.serverStep, StateT.run] at hz
        split at hz
        · rcases q with q | q <;> simp only [mem_support_pure_iff] at hz <;> subst hz <;> exact peerMono_refl w
        · rename_i server found
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          have logged : r.1 ∈ support (PqxdhDeploymentNative.logged
              ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => server.sender) route
                (CborRawCanonicalBuild.canonical codec).frameRead q).run server.records)) :=
            support_simulateQ_run'_subset (PqxdhRecordLiftWorld.primitives setup (CborRawCanonicalBuild.canonical codec)) _
              w.primitive (by
              rw [StateT.run'_eq, support_map]
              exact ⟨r, hr, rfl⟩)
          have handled : r.1.1 ∈ support ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => server.sender) route
              (CborRawCanonicalBuild.canonical codec).frameRead q).run server.records) :=
            support_simulateQ_run'_subset PqxdhDeploymentNative.frameLog _ [] (by
              rw [StateT.run'_eq, support_map]
              exact ⟨r.1, logged, rfl⟩)
          intro keyId present
          unfold PeerSet at present ⊢
          rw [found] at present
          simp only [Option.bind_some] at present
          exact routing_mono _ _ _ _ q server.records r.1.1 handled keyId present
      rcases record with plaintext | raw
      · exact serverStep (.inl plaintext) y hy
      · exact serverStep (.inr raw) y hy
    · have beaconStep : ∀ (q : RawCtxMixedOwner.SourceSpec.Domain)
          (z : RawCtxMixedOwner.SourceSpec.Range q × World n),
          z ∈ support ((PqxdhRecordLiftWorld.beaconStep setup (CborRawCanonicalBuild.canonical codec) owner q).run w) →
            PeerMono w z.2 := by
        intro q z hz
        simp only [PqxdhRecordLiftWorld.beaconStep, StateT.run] at hz
        split at hz
        · simp only [mem_support_pure_iff] at hz
          subst hz
          exact peerMono_refl w
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
          obtain ⟨r, -, rfl⟩ := hz
          exact peerMono_of_server _ _ rfl
      rcases record with plaintext | raw
      · exact beaconStep (.inl plaintext) y hy
      · exact beaconStep (.inr raw) y hy

/-- Every World program, run against the guarded record World, only grows the peer table. -/
theorem world_run_mono {ι KemSK Reader Response α : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) α) (w : World n) (y : α × World n)
    (hy : y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec
      route) work).run w)) : PeerMono w y.2 :=
  simulateQ_run_preserves_inv_of_query _ (fun w' => PeerMono w w')
    (fun query s held z hz => peerMono_trans _ _ _ held (world_mono setup codec route query s z hz)) work w
    (peerMono_refl w) y hy

/-! ## Install grants of the known Build -/

/-- A run of an EnvEffects program grants a key ID (according to `grant` on its result) only if that key ID was vacant before the run and is installed after it. -/
def Grants {β : Type} (work : OracleComp (EnvEffects n) β) (grant : β → U64 → Prop) : Prop :=
  ∀ w y, y ∈ support ((simulateQ PqxdhRecordLiftWorld.effects work).run w) → ∀ keyId, grant y.1 keyId →
    ¬ PeerSet w keyId ∧ PeerSet y.2 keyId

theorem grants_pure {β : Type} (value : β) (grant : β → U64 → Prop) (none : ∀ keyId, ¬ grant value keyId) :
    Grants (pure value : OracleComp (EnvEffects n) β) grant := by
  intro w y hy keyId granted
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
  subst hy
  exact absurd granted (none keyId)

/-- A non-granting prefix keeps a grant of the continuation (the peer table only grows). -/
theorem grants_bind {α β : Type} (work : OracleComp (EnvEffects n) α) (next : α → OracleComp (EnvEffects n) β)
    (grant : β → U64 → Prop) (rest : ∀ a, Grants (next a) grant) : Grants (work >>= next) grant := by
  intro w y hy keyId granted
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨vacant, installed⟩ := rest x.1 x.2 y hy keyId granted
  exact ⟨fun present => vacant (effects_run_mono work w x hx keyId present), installed⟩

theorem grants_map {α β : Type} (f : α → β) (work : OracleComp (EnvEffects n) α) (grant : β → U64 → Prop)
    (base : Grants work fun a keyId => grant (f a) keyId) : Grants (f <$> work) grant := by
  intro w y hy keyId granted
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact base w x hx keyId granted

theorem grants_weaken {β : Type} (work : OracleComp (EnvEffects n) β) (grant grant' : β → U64 → Prop)
    (base : Grants work grant) (weaker : ∀ b keyId, grant' b keyId → grant b keyId) : Grants work grant' :=
  fun w y hy keyId granted => base w y hy keyId (weaker y.1 keyId granted)

theorem grants_install (keyId : U64) (identity : PqxdhRecordLiftInterface.PeerBinding)
    (ref : PqxdhRecordLiftInterface.KernelRef n) :
    Grants ((EnvEffects n).query (.inr (.installServer keyId identity ref)) : OracleComp (EnvEffects n) Bool)
      (fun accepted k => accepted = true ∧ k = keyId) := by
  intro w y hy k granted
  obtain ⟨accepted, rfl⟩ := granted
  rw [simulateQ_spec_query] at hy
  exact install_fresh k identity ref w y hy accepted

/-- The known installation grants exactly the key ID of the published peer. -/
theorem knownInstall_grants {Encoded : Type} (control : pqxdh.ServerState)
    (published : registration.PublishedServerResponse Encoded) :
    Grants (RegistrationNativePairedServerService.knownInstall (n := n) control published)
      (fun result keyId => ∃ peer, result = .ok (.Ok peer) ∧ peer.key_id = keyId) := by
  cases prepared : peer.begin_peer_insert control published with
  | ok inner =>
      cases inner with
      | Ok pending =>
          rw [RegistrationNativePairedServerService.knownInstall_native control published pending prepared, bind_pure_comp]
          apply grants_map
          apply grants_weaken _ _ _ (grants_install pending.peer.binding.assigned_key_id _ _)
          intro accepted keyId granted
          obtain ⟨out, finished, same⟩ := granted
          cases accepted with
          | false => simp [beaconcrypt_core.peer.PublicationFinish.finish] at finished
          | true =>
              simp only [beaconcrypt_core.peer.PublicationFinish.finish] at finished
              refine ⟨rfl, ?_⟩
              cases finished
              exact same.symm
      | Err previous =>
          have pure : RegistrationNativePairedServerService.knownInstall (n := n) control published =
              pure (.ok (.Err previous)) := by
            unfold RegistrationNativePairedServerService.knownInstall
            rw [prepared]
            rfl
          rw [pure]
          exact grants_pure _ _ (fun keyId granted => by simp at granted)
  | fail error =>
      have pure : RegistrationNativePairedServerService.knownInstall (n := n) control published = pure (.fail error) := by
        unfold RegistrationNativePairedServerService.knownInstall
        rw [prepared]
        rfl
      rw [pure]
      exact grants_pure _ _ (fun keyId granted => by simp at granted)
  | div =>
      have pure : RegistrationNativePairedServerService.knownInstall (n := n) control published = pure .div := by
        unfold RegistrationNativePairedServerService.knownInstall
        rw [prepared]
        rfl
      rw [pure]
      exact grants_pure _ _ (fun keyId granted => by simp at granted)

/-- The known post-publication continuation grants exactly the key ID of the published peer. -/
theorem knownAfter_grants {Encoded : Type} (control : pqxdh.ServerState)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    Grants (RegistrationNativePairedServerService.knownAfter (n := n) control published)
      (fun result keyId => ∃ peer, result = .ok (.Ok peer) ∧ peer.key_id = keyId) := by
  cases published with
  | ok inner =>
      cases inner with
      | Ok value => exact knownInstall_grants control value
      | Err previous => exact grants_pure _ _ (fun keyId granted => by simp at granted)
  | fail error => exact grants_pure _ _ (fun keyId granted => by simp at granted)
  | div => exact grants_pure _ _ (fun keyId granted => by simp at granted)

/-- Grants of a two-layer state-transformer program over EnvEffects, from every pair of states. -/
def GrantsM {S₁ S₂ α : Type} (work : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) α) (grant : α → U64 → Prop) :
    Prop :=
  ∀ s₁ s₂, Grants ((work.run s₁).run s₂) fun p keyId => grant p.1.1 keyId

theorem grantsM_pure {S₁ S₂ α : Type} (value : α) (grant : α → U64 → Prop) (none : ∀ keyId, ¬ grant value keyId) :
    GrantsM (pure value : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) α) grant := by
  intro s₁ s₂
  simp only [StateT.run_pure]
  exact grants_pure _ _ (fun keyId => none keyId)

theorem grantsM_bind {S₁ S₂ α β : Type} (work : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) α)
    (next : α → StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) β) (grant : β → U64 → Prop)
    (rest : ∀ a, GrantsM (next a) grant) : GrantsM (work >>= next) grant := by
  intro s₁ s₂
  rw [StateT.run_bind, StateT.run_bind]
  exact grants_bind _ _ _ (fun q => rest q.1.1 q.1.2 q.2)

/-- Reply grant of a Build stage: a published reply grants its key ID. -/
def ReplyGrant {Encoded : Type} (reply : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply Encoded)
    (keyId : U64) : Prop := ∃ encoded, reply = .ok (some (keyId, encoded))

/-- The committing completion step grants exactly the key ID of the peer its service publishes. -/
theorem finished_grants {S Encoded : Type}
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (OracleComp (EnvEffects n))) Encoded)
    (granted : ∀ control reference initial s, Grants ((service control reference initial).run s)
      (fun p keyId => ∃ peer, p.1 = .ok (.Ok peer) ∧ peer.key_id = keyId))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    GrantsM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial)
      ReplyGrant := by
  intro s₁ s₂
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, StateT.run_bind, StateT.run_lift,
    bind_assoc, pure_bind]
  change Grants (((service control reference initial).run s₂) >>= fun q =>
    pure ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit q.1 s₁), q.2)) _
  rw [bind_pure_comp]
  apply grants_map
  apply grants_weaken _ _ _ (granted control reference initial s₂)
  intro q keyId reply
  obtain ⟨encoded, same⟩ := reply
  rcases q with ⟨result, after⟩
  cases result with
  | ok inner =>
      cases inner with
      | Ok published =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same
          simp only [RustM.ok.injEq, Option.some.injEq, Prod.mk.injEq] at same
          exact ⟨published, rfl, same.1⟩
      | Err previous =>
          simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same

/-- After occupancy, only the completion step can publish. -/
theorem afterOccupancy_grants {S₁ S₂ Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT S₁ (StateT S₂ (OracleComp (EnvEffects n)))))
    (reserve : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (StateT S₁ (StateT S₂ (OracleComp (EnvEffects n)))) Encoded)
    (granted : ∀ control reference initial, GrantsM (finish control reference initial) ReplyGrant)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) :
    GrantsM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control
      lookup occupied) ReplyGrant := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · apply grantsM_bind
    intro hashed
    split
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · apply grantsM_bind
      intro admitted
      split
      · exact granted _ _ _
      · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)

/-- The Build completion gate (stored pin, size, occupancy, AD hash, reservation) publishes only through the completion step. -/
theorem complete_grants {S₁ S₂ Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT S₁ (StateT S₂ (OracleComp (EnvEffects n)))))
    (pin : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) Bool)
    (present : U64 → StateT S₁ (StateT S₂ (OracleComp (EnvEffects n))) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (StateT S₁ (StateT S₂ (OracleComp (EnvEffects n)))) Encoded)
    (granted : ∀ control reference initial, GrantsM (finish control reference initial) ReplyGrant)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) :
    GrantsM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present finish
      control ready application) ReplyGrant := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
  apply grantsM_bind
  intro current
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  split
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  · split
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
    · split
      · apply grantsM_bind
        intro occupied
        exact afterOccupancy_grants hash reserve finish granted _ _ occupied
      · exact grantsM_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)

/-- The one-use root-reference Build frontend publishes only through its completion service. -/
theorem frontend_build_grants {S Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT S (OracleComp (EnvEffects n))))
    (pin : session.ServerAuthenticationPin →
      StateT S (OracleComp (EnvEffects n)) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (OracleComp (EnvEffects n)) Bool) (present : U64 → StateT S (OracleComp (EnvEffects n)) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (OracleComp (EnvEffects n))) Encoded)
    (granted : ∀ control reference initial s, Grants ((service control reference initial).run s)
      (fun p keyId => ∃ peer, p.1 = .ok (.Ok peer) ∧ peer.key_id = keyId))
    (handle : Nat) (application : Option (Slice U8)) :
    GrantsM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle
      application) ReplyGrant := by
  intro s₁ s₂
  change Grants (((match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle s₁ with
    | (none, current) => pure (.ok none, current)
    | (some ready, current) => match application with
      | none => pure (.ok none, current)
      | some application => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present
          service ready application).run current : StateT S (OracleComp (EnvEffects n)) _)).run s₂) _
  rcases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle s₁ with ⟨moved, current⟩
  cases moved with
  | none =>
      simp only [StateT.run_pure]
      exact grants_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
  | some ready =>
      cases application with
      | none =>
          simp only [StateT.run_pure]
          exact grants_pure _ _ (fun keyId reply => by simp [ReplyGrant] at reply)
      | some app =>
          exact complete_grants _ _ _ _ _ (finished_grants service granted) current.control ready app current s₂

section Concrete
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]

/-- Collapsed restricted effects of a forwarded EnvEffects program are that program, with the public state kept. -/
theorem forward_collapse {α : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (work : OracleComp (EnvEffects n) α) (s : RegistrationNativePlatformBoundCompiler.PublicState P) :
    simulateQ (effect (n := n)) ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation
      erased helper sign writer initial output) (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work)).run s) =
      (fun r => (r, s)) <$> work := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
      change simulateQ effect ((RegistrationNativePlatformEffectCompiler.effect q).run s >>= fun p =>
        (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer
          initial output) (simulateQ RegistrationNativePlatformPairedServerCompiler.forward (k p.1))).run p.2) = _
      simp only [RegistrationNativePlatformEffectCompiler.effect, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind,
        simulateQ_spec_query]
      refine bind_congr fun a => ?_
      exact ih a s

/-- The known restricted branch, collapsed: the publication, then the known installation on its result with the public state after the publication. -/
theorem collapse_known (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (s : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (collapse (n := n) (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign
      writer control initial (.known output))).run s =
      simulateQ effect ((RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign
        writer initial output (.inl ())).run s) >>= fun p =>
        (fun r => (r, p.2)) <$> RegistrationNativePairedServerService.knownAfter control p.1 := by
  change simulateQ effect ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation
    erased helper sign writer initial output) (RegistrationNativePlatformPairedServerCompiler.known control)).run s) = _
  unfold RegistrationNativePlatformPairedServerCompiler.known
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
  refine bind_congr fun p => ?_
  exact forward_collapse source view failure allocation erased helper sign writer initial output _ p.2

/-- The known completion service grants exactly the key ID of the peer it publishes. -/
theorem service_grants (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (e : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (s : RegistrationNativePlatformBoundCompiler.PublicState P) :
    Grants ((service (slotOf false) source view failure allocation erased helper sign writer hmac e control reference
      initial).run s) (fun p keyId => ∃ peer, p.1 = .ok (.Ok peer) ∧ peer.key_id = keyId) := by
  unfold service
  split
  · rename_i output found
    change Grants ((collapse (n := n) (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation
      erased helper sign writer control initial (.known output))).run s) _
    rw [collapse_known]
    apply grants_bind
    intro p
    apply grants_map
    exact knownAfter_grants control p.1
  · exact grants_pure _ _ (fun keyId granted => by simp at granted)

/-- The known World-external Build grants exactly the key ID of its published reply: a published key ID was vacant in the record World before the Build and is installed after it (fact F1). -/
theorem build_grants {ι KemSK : Type} {base : OracleSpec ι} {mlSource : RegistrationNativeMldsa.Source}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (e : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) :
    Grants ((build (slotOf false) setup credential view failure allocation erased reservePeer helper writer hmac handle
      application).run e) (fun p keyId => ReplyGrant p.1 keyId) := by
  simp only [build, StateT.run]
  apply grants_map
  exact frontend_build_grants _ _ _ _ _ (fun control reference initial s => service_grants setup.source view failure
    allocation erased helper _ writer hmac e control reference initial s) handle application e.front
    (e.world.world.2, e.platform)

end Concrete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerSet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerMono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_of_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerMono_of_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sampled_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sampled_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.resolve_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.resolve_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.markUsed_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.markUsed_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.capability_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.capability_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.effects_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.effects_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.effects_run_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.effects_run_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.install_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.install_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.routing_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.routing_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_run_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_run_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_weaken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_weaken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grants_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.knownInstall_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.knownInstall_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.knownAfter_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.knownAfter_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.GrantsM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.GrantsM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grantsM_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grantsM_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grantsM_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grantsM_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ReplyGrant' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ReplyGrant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finished_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finished_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.afterOccupancy_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.afterOccupancy_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.complete_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.complete_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_build_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_build_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.forward_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.forward_collapse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.collapse_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.collapse_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.service_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.service_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_grants
