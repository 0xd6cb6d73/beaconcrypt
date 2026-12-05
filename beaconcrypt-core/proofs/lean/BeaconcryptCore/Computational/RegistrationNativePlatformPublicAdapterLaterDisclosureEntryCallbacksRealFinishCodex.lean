-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver
/-! The whole root-reference Beacon Finish client under the memo-side handler and under the Codex interpreter.

`flat` is the flattened Codex interpreter of the root-reference Finish client: the source Finish service `ArchivalRootReferenceBeaconFinish.source` (whose client is the literal Word-level source Finish by `ArchivalRootReferenceBeaconFinish.client_source`) run by the Codex body runner of `EntryCallbacksRealFinishWorld`. `memo` is the memo-side Finish handler `EntryCallbacksFinish.memoHandler` at the concrete tail Beacon agreement interpreter. `prefix_step` couples their prefix queries exactly (through `EntryCallbacksRealFinishWorld.prepare_tracks`), `post_step` their post queries exactly (through `post_tracks`), and `EntryCallbacksRealFinishDriver.drive_step` their agreement-driver queries on the admission driver, up to the write-only Word root history. `flat_commutes` and `program_commutes` show that the flattened Codex interpreter commutes with erasing that history, and `client_step` composes the three couplings along the generic run equation `EntryCallbacksFinish.client_run` of the client: equal replies, and the rendered memo poststate is the history-erased Codex poststate, on every branch (finished prefix, every agreement outcome, every post). No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase Commutes)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld (Owners Env BodyState MemoState nativeAt codexAt
  bodyAt)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver (FlatState render flatErase eraseBody flatOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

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
variable (candidate : MlKemSharedSecret) (exposed : Bool) (index : Nat) (packet : Option registration.ResponsePacket)

/-- The flattened Codex interpreter of the root-reference Finish client: the source Finish service `ArchivalRootReferenceBeaconFinish.source` run by the Codex body runner. -/
noncomputable def flat : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
    (StateT (FlatState n mlSource KemSK P) ProbComp) :=
  flatOf setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure
    allocation reserveRegistration reservePeer erased helper candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source (n := n) (mlSource := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index packet)

/-- The memo-side Finish handler at the concrete tail Beacon agreement interpreter. -/
noncomputable def memo : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
    (StateT (MemoState n mlSource KemSK P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler setup.hmac
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
      exposed) setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index packet

local notation "FLAT" => flat (n := n) (P := P) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
  credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed index packet
local notation "MEMO" => memo (n := n) (P := P) setup selected pairs publicKey challenge exposed index packet
local notation "WORDRUN" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed

/-- The Finish prefix query: the memo-side tail prefix and the Codex source prefix agree exactly at the rendered state. -/
theorem prefix_step (start : RegistrationNativeKemServerState.State n mlSource) (before : MemoState n mlSource KemSK P) :
    Prod.map id (render start) <$> (MEMO (.inl ())).run before = (FLAT (.inl ())).run (render start before) := by
  have tracked := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.prepare_tracks setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
    reserveRegistration reservePeer erased helper candidate exposed start before.1.cache index packet before.2
  change Prod.map id (render start) <$> ((fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail setup index packet).run before.2) =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (WORDRUN ((fun prepared => (prepared, before.1.roots)) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare setup index packet)).run
        (bodyAt start before.1.cache before.2)
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_map, ← tracked, Functor.map_map,
    Functor.map_map, Functor.map_map]
  rfl

/-- The Finish post query: the memo-side root-restoring post and the Codex reference-only post agree exactly at the rendered state. -/
theorem post_step (start : RegistrationNativeKemServerState.State n mlSource) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (before : MemoState n mlSource KemSK P) :
    Prod.map id (render start) <$> (MEMO (.inr (owner, oneTime, .inr ready))).run before =
      (FLAT (.inr (owner, oneTime, .inr ready))).run (render start before) := by
  have tracked := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.post_tracks setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
    reserveRegistration reservePeer erased helper candidate exposed start before.1.cache index owner before.1.roots ready before.2
  change Prod.map id (render start) <$> ((fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postRootTail setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner before.1.roots
        ready).run before.2) =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (WORDRUN ((fun reply => (reply, before.1.roots)) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner before.1.roots
          ready)).run (bodyAt start before.1.cache before.2)
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_map, ← tracked, Functor.map_map,
    Functor.map_map, Functor.map_map]
  rfl

/-- Every flattened Codex Finish query commutes with erasing the Word root history. -/
theorem flat_commutes (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain) :
    Commutes flatErase (FLAT query) := by
  intro before
  have commuted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.wordRun_commutes setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
    reserveRegistration reservePeer erased helper candidate exposed
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source (n := n) (mlSource := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index packet) query).run before.1)
    before.2
  have mapped := congrArg (fun run => (fun result => (result.1.1, (result.1.2, result.2))) <$> run) commuted
  simp only [Functor.map_map, Prod.map, id_eq] at mapped
  simp only [flat, flatOf, StateT.run, Functor.map_map, Prod.map, id_eq, flatErase]
  exact mapped

/-- Whole flattened Codex Finish programs commute with erasing the Word root history. -/
theorem program_commutes {α : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)) α) :
    Commutes flatErase (simulateQ FLAT work) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_simulateQ flatErase (fun _ => rfl) _
    (flat_commutes setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper candidate exposed index packet) work

omit primitive in
private theorem compose {β γ : Type} (start : RegistrationNativeKemServerState.State n mlSource)
    (memoFirst : ProbComp (β × MemoState n mlSource KemSK P)) (codexFirst : ProbComp (β × FlatState n mlSource KemSK P))
    (memoNext : β → StateT (MemoState n mlSource KemSK P) ProbComp γ)
    (codexNext : β → StateT (FlatState n mlSource KemSK P) ProbComp γ)
    (first : Prod.map id (render start) <$> memoFirst = Prod.map id flatErase <$> codexFirst)
    (next : ∀ value before, Prod.map id (render start) <$> (memoNext value).run before = (codexNext value).run (render start before))
    (commutes : ∀ value, Commutes flatErase (codexNext value)) :
    Prod.map id (render start) <$> (memoFirst >>= fun result => (memoNext result.1).run result.2) =
      Prod.map id flatErase <$> (codexFirst >>= fun result => (codexNext result.1).run result.2) := by
  have codexSide : Prod.map id flatErase <$> (codexFirst >>= fun result => (codexNext result.1).run result.2) =
      (Prod.map id flatErase <$> codexFirst) >>= fun result => Prod.map id flatErase <$> (codexNext result.1).run result.2 := by
    rw [map_bind, bind_map_left]
    exact bind_congr fun result => commutes result.1 result.2
  rw [codexSide, ← first, bind_map_left, map_bind]
  refine bind_congr fun result => ?_
  show Prod.map id (render start) <$> (memoNext result.1).run result.2 =
    Prod.map id flatErase <$> (codexNext result.1).run (render start result.2)
  rw [← next result.1 result.2, Functor.map_map]
  rfl

/-- The whole root-reference Finish client under the memo-side handler and under the flattened Codex interpreter: equal replies, and the rendered memo poststate is the history-erased Codex poststate. -/
theorem client_step (start : RegistrationNativeKemServerState.State n mlSource) (before : MemoState n mlSource KemSK P) :
    Prod.map id (render start) <$>
      (simulateQ MEMO RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before =
      Prod.map id flatErase <$>
        (simulateQ FLAT RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (render start before) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run MEMO,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run FLAT,
    ← prefix_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper candidate exposed index packet start before,
    map_bind, map_bind, bind_map_left]
  refine bind_congr fun first => ?_
  rcases first with ⟨prepared, after⟩
  cases prepared with
  | finished result =>
    simp only [map_pure]
    rfl
  | authenticated owner oneTime authenticated =>
    dsimp only [Prod.map, id_eq]
    have driverMemo : (fun query => MEMO (.inr (owner, oneTime, .inl query))) =
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
            challenge exposed owner oneTime) := rfl
    have driverFlat : (fun query => FLAT (.inr (owner, oneTime, .inl query))) =
        flatOf setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
          failure allocation reserveRegistration reservePeer erased helper candidate exposed
          ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged (n := n) (mlSource := mlSource) (E := E)
            (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup owner oneTime).mapStateTBase
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source) := rfl
    have drive := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.drive_step setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
      reserveRegistration reservePeer erased helper candidate exposed start owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed 9 _ _) after
    rw [driverMemo, driverFlat]
    exact compose start _ _ (γ := RustM (Option Pqxdh.Bytes))
      (fun result => MEMO (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result))))
      (fun result => FLAT (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result)))) drive
      (fun result current => post_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame
        writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed index packet start owner
        oneTime _ current)
      (fun result => flat_commutes setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed index packet _)

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.memo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.memo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.prefix_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.prefix_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.post_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.post_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.program_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.program_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.client_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.client_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex
