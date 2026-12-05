-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish
import BeaconcryptCore.Computational.RegistrationNativeKemWorldEffects
/-! Rendering of the later-disclosure entry Finish tail into the Codex Finish body, and the World-only frontend coupling.

The Codex Finish (`ArchivalWordBeaconFree.finish`) opens the native state with one ambient `get`, runs the Beacon Finish body on the owner roster and the environment journal of that opened state, and commits both at the end; during the body its native state keeps the opened owners and journal, and only the record World (through the native `.world` leaf, which masks the uniform-draw counter) changes. The memo-side Finish of the entry layer runs the same Beacon frontend programs on the tail of the entry state (`EntryCallbacksFinish.runFrontend`), writing owners and journal back after every program.

`nativeAt start tail` is the Codex native state during the body: the opened native state `start` with the live, masked record World of the tail and the tail's parsed-attempt counter. `codexAt` adds platform, provider (empty Word root history) and root cache, and `bodyAt` the owner roster and erased journal of the tail. `world_step` and `world_program` show that every World query and every World program of the tail is the same query or program on the Codex native World leaf at the rendered state; the masks on the two sides are reconciled by `RegistrationNativeKemWorldEffects.effects_input` (the World never reads its uniform-draw counter). `wordRun` runs a Word-level frontend program from a Codex body state; `Tracks` says that a tail program and a Word-level program correspond under the rendering, and `tracks_pure`, `tracks_bind`, `tracks_map` and `frontend_tracks` compose it. `prepare_tracks` and `post_tracks` are the two concrete instances: the tail Finish prefix `EntryCallbacksFinish.prepareTail` tracks the source prefix `ArchivalRootReferenceBeaconPreparation.prepare`, and the memo-side post `EntryCallbacksFinish.postRootTail` tracks the source post `ArchivalRootReferenceBeaconClient.post`. `coins_program` is the coin-leaf form used by the Beacon agreement primitives. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf (CodexState)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (function : A → B) (work : StateT S m A)
    (before : S) : (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

/-- The Beacon owner roster. -/
abbrev Owners (mlSource : RegistrationNativeMldsa.Source) := RegistrationNativeBeaconFrontend.State mlSource
/-- The Beacon environment journal of the Server role-backend Local World. -/
abbrev Env := RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
/-- The Codex Finish-body state: owners, environment journal and changed-root model state. -/
abbrev BodyState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  Owners mlSource × (Env × CodexState n mlSource KemSK P)
/-- The memo-side Finish state. -/
abbrev MemoState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × Tail n mlSource KemSK P

/-- The Codex native state during the Finish body: the native state opened at the start, with the live record World of the tail (masked) and the tail's parsed-attempt counter. -/
def nativeAt (start : RegistrationNativeKemServerState.State n mlSource) (tail : Tail n mlSource KemSK P) :
    RegistrationNativeKemServerState.State n mlSource :=
  ⟨{ start.server with world := { start.server.world with world :=
      (RegistrationNativeKemWorldUniform.mask tail.world.world.1, start.server.world.world.2) } },
    start.beacons, tail.parsedAccepts⟩

/-- The changed-root model state a tail stands for during the Finish body. -/
def codexAt (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (tail : Tail n mlSource KemSK P) : CodexState n mlSource KemSK P :=
  (((nativeAt start tail, tail.platform), (tail.provider, [])), cache)

/-- The Codex body state a tail stands for. -/
def bodyAt (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (tail : Tail n mlSource KemSK P) : BodyState n mlSource KemSK P :=
  (tail.beacons, (RegistrationWorldAgreementCompiler.erase tail.world, codexAt start cache tail))

section Concrete
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (candidate : MlKemSharedSecret) (exposed : Bool)

local notation "SERVICE" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service (n := n)
  (mlSource := mlSource) (P := P) setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed

/-- One World query of the tail is one native World leaf of the Codex, at the rendered state. -/
theorem world_step (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (tail : Tail n mlSource KemSK P) :
    Prod.map id (codexAt start cache) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail query).run tail =
      (simulateQ SERVICE (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld (n := n) (source := mlSource)
        (E := E) (KemSK := KemSK) query)).run (codexAt start cache tail) := by
  have same := congrArg (fun work => (fun result => (result.1, codexAt start cache
      { tail with world := { tail.world with world := (result.2, tail.world.world.2) } })) <$> work)
    (RegistrationNativeKemWorldEffects.effects_input query tail.world.world.1)
  simp only [Functor.map_map, Prod.map, id_eq] at same
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail,
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map]
  simp only [Prod.map, id_eq]
  exact same

local notation "WORLDTAIL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail (n := n)
  (mlSource := mlSource) (KemSK := KemSK) (P := P)
local notation "WORDWORLD" => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld (n := n) (source := mlSource)
  (E := E) (KemSK := KemSK)

/-- Whole World programs of the tail are the same programs on the Codex native World leaf, at the rendered state. -/
theorem world_program {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value) (tail : Tail n mlSource KemSK P) :
    Prod.map id (codexAt start cache) <$> (simulateQ WORLDTAIL work).run tail =
      (simulateQ SERVICE (simulateQ WORDWORLD work)).run (codexAt start cache tail) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq WORLDTAIL (SERVICE ∘ₛ WORDWORLD) (codexAt start cache)
    (fun query current => by
      rw [QueryImpl.apply_compose]
      exact world_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache query current)
    work tail

/-- The Codex body runner of a Word-level Beacon frontend program. -/
noncomputable def wordRun {Value : Type}
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) :
    StateT (BodyState n mlSource KemSK P) ProbComp Value := fun before =>
  (fun result => (result.1.1.1, (result.1.1.2, (result.1.2, result.2)))) <$>
    (simulateQ SERVICE ((work.run before.1).run before.2.1)).run before.2.2

local notation "WORDRUN" => wordRun setup checks representation created selected pairs publicKey challenge wire route reserveFrame
  writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed

omit primitive in
private theorem erase_join (env : Env) (world : PqxdhRecordLiftWorld.State n) :
    RegistrationWorldAgreementCompiler.erase (RegistrationWorldAgreementCompiler.join env world) = env := by
  cases env
  rfl

theorem wordRun_run {Value : Type}
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) (before : BodyState n mlSource KemSK P) :
    (WORDRUN work).run before = (fun result => (result.1.1.1, (result.1.1.2, (result.1.2, result.2)))) <$>
      (simulateQ SERVICE ((work.run before.1).run before.2.1)).run before.2.2 := rfl

theorem wordRun_pure {Value : Type} (value : Value) (before : BodyState n mlSource KemSK P) :
    (WORDRUN (pure value)).run before = pure (value, before) := by
  rw [wordRun_run, StateT.run_pure, StateT.run_pure, simulateQ_pure, StateT.run_pure, map_pure]

theorem wordRun_bind {Value Other : Type}
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (next : Value → RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Other)
    (before : BodyState n mlSource KemSK P) :
    (WORDRUN (work >>= next)).run before =
      (WORDRUN work).run before >>= fun result => (WORDRUN (next result.1)).run result.2 := by
  simp only [wordRun_run, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

theorem wordRun_map {Value Other : Type} (function : Value → Other)
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (before : BodyState n mlSource KemSK P) :
    (WORDRUN (function <$> work)).run before = Prod.map function id <$> (WORDRUN work).run before := by
  simp only [wordRun_run, StateT.run_map, simulateQ_map, Functor.map_map]
  rfl

/-- A tail program tracks a Word-level frontend program when the Codex body runner, from the rendered body state, is the rendered tail run. -/
def Tracks {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (tailWork : StateT (Tail n mlSource KemSK P) ProbComp Value)
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) : Prop :=
  ∀ tail, Prod.map id (bodyAt start cache) <$> tailWork.run tail = (WORDRUN work).run (bodyAt start cache tail)

local notation "TRACKS" => Tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame
  writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed

theorem tracks_pure {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (value : Value) : TRACKS start cache (pure value) (pure value) := by
  intro tail
  rw [wordRun_pure, StateT.run_pure, map_pure]
  rfl

theorem tracks_bind {Value Other : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (tailWork : StateT (Tail n mlSource KemSK P) ProbComp Value)
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (tailNext : Value → StateT (Tail n mlSource KemSK P) ProbComp Other)
    (next : Value → RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Other)
    (first : TRACKS start cache tailWork work) (rest : ∀ value, TRACKS start cache (tailNext value) (next value)) :
    TRACKS start cache (tailWork >>= tailNext) (work >>= next) := by
  intro tail
  rw [wordRun_bind, ← first tail, bind_map_left, StateT.run_bind, map_bind]
  exact bind_congr fun result => rest result.1 result.2

theorem tracks_map {Value Other : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (function : Value → Other) (tailWork : StateT (Tail n mlSource KemSK P) ProbComp Value)
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (first : TRACKS start cache tailWork work) : TRACKS start cache (function <$> tailWork) (function <$> work) := by
  intro tail
  rw [wordRun_map, ← first tail, StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- The tail run of a World-only Beacon frontend program tracks the Word-level frontend program. -/
theorem frontend_tracks {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) :
    TRACKS start cache (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend work quiet)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend work quiet) := by
  intro tail
  have same := world_program setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict ((work.run tail.beacons).run
      (RegistrationWorldAgreementCompiler.erase tail.world)) (quiet _ _)) tail
  rw [wordRun_run]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend,
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend, StateT.run, bodyAt]
  simp only [StateT.run] at same
  rw [← same, Functor.map_map, Functor.map_map]
  congr 1

theorem wordRun_get (before : BodyState n mlSource KemSK P) :
    (WORDRUN (get : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) (Owners mlSource))).run before = pure (before.1, before) := by
  rw [wordRun_run, StateT.run_get, StateT.run_pure, simulateQ_pure, StateT.run_pure, map_pure]

omit primitive in
theorem bodyAt_owners (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (tail : Tail n mlSource KemSK P) : (bodyAt start cache tail).1 = tail.beacons := rfl

/-- The tail form of the source authentication choice tracks the Word-level choice. -/
theorem choice_tracks (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    TRACKS start cache (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.choiceTail index owner oneTime reply)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.choice index owner oneTime reply) := by
  have rejected := fun (result : RustM (Option Pqxdh.Bytes)) =>
    tracks_map setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished (mlSource := mlSource)) _ _
      (frontend_tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
        view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner result)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner result))
  have restored := fun (result : RustM (Option Pqxdh.Bytes)) =>
    tracks_map setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished (mlSource := mlSource)) _ _
      (frontend_tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
        view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner result)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner result))
  have pureCase := tracks_pure setup checks representation created selected pairs publicKey challenge wire route
    reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
    (Value := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared mlSource) start cache
  cases reply with
  | fail error => exact rejected _
  | div => exact rejected _
  | ok result =>
    cases result with
    | Err error => cases error with
      | Rejected _ => exact restored _
      | Aborted _ => exact rejected _
    | Ok authenticated => exact pureCase _

/-- The tail form of the source Finish prefix tracks the Word-level prefix `ArchivalRootReferenceBeaconPreparation.prepare`. -/
theorem prepare_tracks (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    TRACKS start cache (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail setup index packet)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare setup index packet) := by
  intro tail
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare
  rw [StateT.run_bind, wordRun_bind, StateT.run_get, wordRun_get, pure_bind, pure_bind]
  rw [bodyAt_owners]
  have pureCase := tracks_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
    (Value := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared mlSource) start cache
  rcases tail.beacons[index]? with _ | owner
  · exact pureCase _ tail
  · cases phase : owner.phase
    all_goals simp only [phase]
    all_goals try exact pureCase _ tail
    rename_i pending oneTime
    cases aborted : pending.aborted_state with
    | fail error => exact pureCase _ tail
    | div => exact pureCase _ tail
    | ok control =>
    exact tracks_bind setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache _ _ _ _
      (frontend_tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
        view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache _ _)
      (fun reply => choice_tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache _ _ _ reply) tail

/-- The memo-side Beacon post tracks the source reference-only post `ArchivalRootReferenceBeaconClient.post`. -/
theorem post_tracks (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (roots : Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    TRACKS start cache (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postRootTail setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner roots ready)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner roots ready) :=
  frontend_tracks setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
    view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache _ _

/-- Whole coin programs of the tail are the same programs on the Codex coin leaf, at the rendered state. -/
theorem coins_program {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (work : ProbComp Value) (tail : Tail n mlSource KemSK P) :
    Prod.map id (codexAt start cache) <$> (simulateQ (fun coin => WORLDTAIL (.inl coin)) work).run tail =
      (simulateQ SERVICE (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins (n := n)
        (source := mlSource) (E := E) (KemSK := KemSK)) work)).run (codexAt start cache tail) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (codexAt start cache)
    (fun coin current => by
      rw [QueryImpl.apply_compose]
      exact world_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache (.inl coin) current)
    work tail

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.BodyState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.BodyState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.MemoState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.MemoState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.nativeAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.nativeAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.codexAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.codexAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.bodyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.bodyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.world_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.world_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.world_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.world_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.Tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.tracks_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.frontend_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.frontend_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.bodyAt_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.bodyAt_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.choice_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.choice_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.prepare_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.prepare_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.post_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.post_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.coins_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.coins_program

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld
