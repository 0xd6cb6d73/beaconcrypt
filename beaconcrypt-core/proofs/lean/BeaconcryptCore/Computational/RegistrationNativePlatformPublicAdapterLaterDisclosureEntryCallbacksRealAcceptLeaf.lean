-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
/-! Leafwise coupling of the private memo Current Accept handler with the Codex Accept interpreter.

The Codex side of an Accept callback, after the uniform-root interpreter, runs the root-reference Current client through `ArchivalRootReferenceCurrent.source` into the Word server interface and then through the changed-root model `ArchivalWordRootModel.service` over the actual concrete ambient (`flat`, the flattened product-state interpreter with the root map as first coordinate). The memo side is the private memo Current handler `ArchivalRootReferenceCurrentMemo.handler` with the concrete tail agreement interpreter and the tail side interpreter of the entry Accept stage (`memo`).

`codex` renders a memo-side state as the Codex state it stands for: the root map of the memo, the Word state restored from the token store and the tail at that root map (with empty Word root history), and the memo root cache; `codexMasked` additionally applies the World uniform-accounting mask. The theorems of this module show, for each boundary query (view, tick, pin, authentication, reservation) and for retention, that the memo step followed by `codexMasked` is the Codex step followed by erasing the Word root history, from the rendered state. The tick lemma starts from the unmasked rendering (the Codex state at callback entry); every other lemma starts from the masked rendering. Authentication uses that the World authentication commutes with the mask (`RealAcceptCommute.begin_commutes`); retention uses `ArchivalRootReferenceStore.native_retain`. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (function : A → B) (work : StateT S m A)
    (before : S) : (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  change work >>= (fun value => pure (value, before)) = _
  rw [bind_pure_comp]

/-- The memo-side state of the Accept stage. -/
abbrev MemoState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P)

/-- The Codex changed-root model state over the uniform root cache. -/
abbrev CodexState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := mlSource) (P := P) (KemSK := KemSK)
    (Cache := RootOracle.QueryCache)

/-- The flattened Codex state: the root map of the root-reference client and the changed-root model state. -/
abbrev FlatState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) := Roots × CodexState n mlSource KemSK P

/-- Mask the record World uniform-accounting coordinate of a tail. -/
def maskTail (tail : Tail n mlSource KemSK P) : Tail n mlSource KemSK P :=
  { tail with world := { tail.world with world := (RegistrationNativeKemWorldUniform.mask tail.world.world.1, tail.world.world.2) } }

/-- The Word state restored from a token store and a tail at a root map, with empty Word root history. -/
def word (roots : Roots) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (tail : Tail n mlSource KemSK P) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P) (KemSK := KemSK) :=
  ((⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore roots front tail.world, tail.beacons,
    tail.parsedAccepts⟩, tail.platform), (tail.provider, []))

/-- The Codex state a memo-side state stands for. -/
def codex (memo : MemoState n mlSource KemSK P) : FlatState n mlSource KemSK P :=
  (memo.1.roots, (word memo.1.roots memo.2.1 memo.2.2, memo.1.cache))

/-- The same with the World uniform-accounting coordinate masked. -/
def codexMasked (memo : MemoState n mlSource KemSK P) : FlatState n mlSource KemSK P :=
  (memo.1.roots, (word memo.1.roots memo.2.1 (maskTail memo.2.2), memo.1.cache))

/-- Erase the Word root history of a flattened Codex state. -/
def flatErase (state : FlatState n mlSource KemSK P) : FlatState n mlSource KemSK P := (state.1, erase state.2)

private theorem authenticate_apply {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (route : RawCtxServerRouting.SenderDecoder) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (world : RegistrationServerRootCompiler.Local n) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate setup codec route verify pin packet world =
      (fun result => (result.1, { world with world := (result.2, world.world.2) })) <$>
        (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run world.world.1 :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate_run setup codec route verify pin packet world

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

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The Codex changed-root model over the concrete ambient and the uniform root leaf. -/
noncomputable def service : QueryImpl
    (RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK))
    (StateT (CodexState n mlSource KemSK P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup amb selected pairs publicKey challenge candidate
    (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed

/-- The flattened Codex interpreter of the root-reference Current client. -/
noncomputable def flat : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
    (StateT (FlatState n mlSource KemSK P) ProbComp) :=
  ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
    failure allocation reserveRegistration reservePeer erased helper candidate exposed).mapStateTBase
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source (n := n) (mlSource := mlSource) (E := E)
        (KemSK := KemSK) checks)).flattenStateT

/-- The private memo Current handler of the Accept stage. -/
noncomputable def memo (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (StateT (MemoState n mlSource KemSK P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler (World := Unit) setup.hmac
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
      selected pairs publicKey challenge exposed)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail front setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route mlSource.verify
      reserveRegistration)

local notation "FLAT" => flat setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
  credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
local notation "MEMO" => memo setup checks representation created selected pairs publicKey challenge wire route reserveRegistration exposed

/-- One flattened Codex step runs the Word interpretation of the root-reference source step. -/
theorem flat_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : FlatState n mlSource KemSK P) :
    (FLAT query).run before = (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
        view failure allocation reserveRegistration reservePeer erased helper candidate exposed)
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source (n := n) (mlSource := mlSource) (E := E)
          (KemSK := KemSK) checks query).run before.1)).run before.2 := by
  rcases before with ⟨roots, state⟩
  rfl

/-- The parsed-attempt tick from the unmasked rendering. -/
theorem tick_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) :
    Prod.map id codexMasked <$> ((MEMO front) (.inr .tick)).run before =
      Prod.map id flatErase <$> (FLAT (.inr .tick)).run (codex before) := by
  rw [flat_run]
  simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put, service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient, StateT.run, map_pure, Functor.map_map]
  rfl

/-- The view read from the masked rendering. -/
theorem view_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) :
    Prod.map id codexMasked <$> ((MEMO front) (.inr .view)).run before =
      Prod.map id flatErase <$> (FLAT (.inr .view)).run (codexMasked before) := by
  rw [flat_run]
  simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient, StateT.run, map_pure, Functor.map_map]
  rfl

/-- The stored pin read from the masked rendering, while the token store keeps the stored frontend pin. -/
theorem pin_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) (pinned : before.2.1.pin = front.pin) :
    Prod.map id codexMasked <$> ((MEMO front) (.inr .pin)).run before =
      Prod.map id flatErase <$> (FLAT (.inr .pin)).run (codexMasked before) := by
  rw [flat_run]
  simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,




    StateT.run, map_pure, Functor.map_map]
  rw [← pinned]
  rfl

/-- Platform reservation from the masked rendering. -/
theorem reserve_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) :
    Prod.map id codexMasked <$> ((MEMO front) (.inr .reserve)).run before =
      Prod.map id flatErase <$> (FLAT (.inr .reserve)).run (codexMasked before) := by
  rw [flat_run]
  simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, lift_apply, Functor.map_map,
    simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient]
  rfl

/-- World Init authentication from the masked rendering; the Codex step authenticates on the masked World, the memo step on the unmasked one, and they agree after the mask (`begin_commutes`). -/
theorem authenticate_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Prod.map id codexMasked <$> ((MEMO front) (.inr (.authenticate pin packet))).run before =
      Prod.map id flatErase <$> (FLAT (.inr (.authenticate pin packet))).run (codexMasked before) := by
  have commuted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.begin_commutes (n := n)
    setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route mlSource.verify
    pin packet before.2.2.world.world.1
  have memoSide : Prod.map id codexMasked <$> ((MEMO front) (.inr (.authenticate pin packet))).run before =
      (fun result => (result.1, codexMasked (before.1, (before.2.1, { before.2.2 with world :=
        { before.2.2.world with world := (result.2, before.2.2.world.world.2) } })))) <$>
        (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (RegistrationWorldAuthentication.begin setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route mlSource.verify
            pin packet).run before.2.2.world.world.1) := by
    simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail,
      authenticate_apply, StateT.run, Functor.map_map]
    congr 1
  have codexSide : Prod.map id flatErase <$> (FLAT (.inr (.authenticate pin packet))).run (codexMasked before) =
      (fun result => (result.1, codexMasked (before.1, (before.2.1, { before.2.2 with world :=
        { before.2.2.world with world := (result.2, before.2.2.world.world.2) } })))) <$>
        (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (RegistrationWorldAuthentication.begin setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route mlSource.verify
            pin packet).run (RegistrationNativeKemWorldUniform.mask before.2.2.world.world.1)) := by
    rw [flat_run]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
      RegistrationNativePlatformSourceAccept.authenticate, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, lift_apply, Functor.map_map,
      simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient]
    congr 1
  rw [memoSide, codexSide, commuted]

/-- Retention of a completed Server agreement from the masked rendering: the memo token store retains the reference, the Codex Server retains the restored native agreement (`ArchivalRootReferenceStore.native_retain`). -/
theorem retain_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : MemoState n mlSource KemSK P) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    Prod.map id codexMasked <$> ((MEMO front) (.inl (.inr ready))).run before =
      Prod.map id flatErase <$> (FLAT (.inl (.inr ready))).run (codexMasked before) := by
  have retained := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain before.1.roots
    (fun _ : Unit => (maskTail before.2.2).world) ready before.2.1 created
  have memoSide : Prod.map id codexMasked <$> ((MEMO front) (.inl (.inr ready))).run before =
      (fun result => (result.1, (before.1.roots,
        (((RegistrationNativeKemServerState.mask ⟨result.2, before.2.2.beacons, before.2.2.parsedAccepts⟩, before.2.2.platform),
          (before.2.2.provider, [])), before.1.cache)))) <$>
        (Prod.map id (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.roots
          (fun _ : Unit => (maskTail before.2.2).world)) <$>
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before.2.1) := by
    simp only [memo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.handler, StateT.run, Functor.map_map]
    rfl
  have codexSide : Prod.map id flatErase <$> (FLAT (.inl (.inr ready))).run (codexMasked before) =
      (fun result => (result.1, (before.1.roots,
        (((RegistrationNativeKemServerState.mask ⟨result.2, before.2.2.beacons, before.2.2.parsedAccepts⟩, before.2.2.platform),
          (before.2.2.provider, [])), before.1.cache)))) <$>
        (RegistrationServerNativeSource.retain created
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native before.1.roots ready)).run
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.roots
            (fun _ : Unit => (maskTail before.2.2).world) before.2.1) := by
    rw [flat_run]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      service, RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
      RegistrationNativePlatformServerSdk.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, lift_apply, Functor.map_map,
      simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient]
    rfl
  rw [memoSide, codexSide, retained]

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.MemoState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.MemoState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.CodexState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.CodexState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.FlatState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.FlatState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.maskTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.maskTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.codex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.codex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.codexMasked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.codexMasked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flatErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flatErase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.tick_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.tick_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.view_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.view_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.pin_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.pin_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.reserve_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.reserve_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.authenticate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.authenticate_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.retain_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.retain_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf
