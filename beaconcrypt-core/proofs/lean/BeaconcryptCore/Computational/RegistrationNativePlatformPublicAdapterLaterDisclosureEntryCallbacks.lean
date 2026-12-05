-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary
/-! Callback-level later-disclosure entry family and template service (dispatcher).

`family` is the root-free executable counterpart of the archival Codex low callback service. It dispatches every low query of `RegistrationNativePlatformPublicAdapterLowSpec.Spec` exactly like the actual raw adapter used by the Codex compiler (`RegistrationNativeRawAdapter.adapter` at `RegistrationNativeConcreteCodec.wire`, reached through `ArchivalWordTyped.free`): a malformed Init packet is refused before any typed effect, Build always reaches its one-use typed callback (with the source's default/empty application conversion), Finish always reaches its typed lifecycle (with a failed response parse passed as `none`), and the replies are projected by the same `resultOption`/`responseOption`. Accept runs the entry Accept stage (`EntryCallbacksAccept.accept`), Build the entry Build stage (`EntryCallbacksBuild.build`), Finish the entry Finish stage (`EntryCallbacksFinish.finish`), and every other constructor (coins, Beacon create, Init bundle, HMAC, hash, record sends and the trusted oversized-send refusals) the root-free quiet stage (`EntryCallbacksQuiet.quiet`). Accept and Finish additionally apply the Current World uniform-accounting projection after the callback, as the actual Current and native ambient wrappers do; this only resets the private sampler counter and is idempotent.

`service` assembles the ordinal-indexed template service: an indexed low query runs `family` in the mode selected by the Accept ordinal (`ArchivalIndexedFamily.exposed`), the post interface (coins, public HMAC, public hash) runs the corresponding quiet callbacks, and the template Get oracle is answered by the zero-root rendering of the entry state (`EntryCallbacksBoundary.shadow`), which the template reads only through root-independent observations (`EntryCallbacksBoundary.get_shadow`).

`family_bound` and `service_bound` give the entry value-request allowance per callback: at most one at Accept and at Finish and none elsewhere. `family_wellFormed` and `service_wellFormed` show that the entry invariant together with the coupling of the real entry table to a private memo cache (`Settled`) survives every callback under the real entry service. `Joint` is the joint relation of an entry state and table with a Codex Word state and uniform-root cache, and `FamilyReal` states the per-callback relational coupling of the entry family under the real entry service with the Codex service under the uniform-root service; `family_real_quiet` proves it for every quiet constructor with no premise beyond the joint relation. The Accept, Build and Finish cases of `FamilyReal` are not proved here. No root map, root rendering or root-carrying memo occurs in `family`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State WellFormed restore)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec realImpl table)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- Callback-level entry family: every low callback on the root-free entry state, querying only the entry oracle. -/
abbrev Family (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))

/-- Ordinal-indexed template service on the root-free entry state. -/
abbrev Service (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
    (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))

/-- The typed Build reply conversion of the Codex typed handler (`ArchivalKemTyped.handler`). -/
def buildReply (result : RustM (Option (U64 × alloc.vec.Vec U8))) : RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result
  RustM.ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

/-- The Current World uniform-accounting projection on the entry state. -/
def maskEntry (before : State n mlSource KemSK P) : State n mlSource KemSK P :=
  { before with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld before.world }

/-- The entry invariant does not read the World. -/
theorem wellFormed_world (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (world : RegistrationServerRootCompiler.Local n) (prior : WellFormed source hmac memo before) :
    WellFormed source hmac memo { before with world := world } := prior

/-- The entry invariant holds for some private memo whose root cache the real entry table is the image of. -/
def Settled (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    Prop :=
  ∃ memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State,
    WellFormed source hmac memo entry.1 ∧ entry.2.1 = table source memo.cache

/-- Joint relation of an entry state with its real entry table and a Codex Word state with its uniform-root cache: some private memo satisfies the entry invariant, the Codex state is the root restoration of the entry state at the memo roots with some Word root history, the entry table is the image of the memo root cache and the uniform-root cache is that memo cache. -/
def Joint (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK) × PqxdhCorrelatedExpand.RootOracle.QueryCache) : Prop :=
  ∃ (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)),
    WellFormed source hmac memo entry.1 ∧ codex.1 = restore memo.roots history entry.1 ∧
      entry.2.1 = table source memo.cache ∧ codex.2 = memo.cache

/-- The joint relation forgets to the settled entry invariant. -/
theorem joint_settled (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK) × PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (joint : Joint source hmac entry codex) : Settled source hmac entry := by
  obtain ⟨memo, _, prior, _, tabled, _⟩ := joint
  exact ⟨memo, prior, tabled⟩

/-- The cold entry state with the empty real entry table is jointly related to the cold Codex Word state with the empty uniform-root cache, for any startup client without Server sessions. -/
theorem cold_joint (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (client : RegistrationNativeKemServerState.State n mlSource) (previous : P) (empty : client.server.sessions = []) :
    Joint source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK) client previous,
        ((∅ : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache), 0))
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) (client, previous),
        (∅ : PqxdhCorrelatedExpand.RootOracle.QueryCache)) :=
  ⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [],
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold_wellFormed source hmac roots _ _ _ _ _ _ _ _,
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.cold_source roots client previous empty).symm, rfl, rfl⟩

/-- Every supported actual startup gives jointly related cold states (the empty-session premise is discharged by `start_sessions`). -/
theorem cold_start_joint {σ : Type} {spec : OracleSpec σ} (setup : PqxdhServerAuthExperiment.Setup spec KemSK)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup mlSource ensureInit identityIndex serverKeyId))
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) (previous : P) :
    Joint source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
        (RegistrationNativeKemServerState.project initial.state) previous,
        ((∅ : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache), 0))
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK)
        (RegistrationNativeKemServerState.project initial.state, previous), (∅ : PqxdhCorrelatedExpand.RootOracle.QueryCache)) :=
  cold_joint source hmac roots _ previous
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.start_sessions setup mlSource ensureInit identityIndex
      serverKeyId initial supported)

section Family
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

/-- The typed Accept callback: the entry Accept stage with the actual Server agreement interpreter, the actual ledger codec of the Current authentication leaf and the stored-pin ML-DSA verifier, followed by the Current uniform projection. -/
noncomputable def acceptCallback (exposed : Bool) (packet : registration.InitPacket) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option Nat)) := fun before =>
  (fun result => (result.1, maskEntry result.2)) <$>
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
        selected pairs publicKey challenge exposed)
      setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
      mlSource.verify reserveRegistration packet).run before

/-- The typed Build callback: the entry Build stage at the actual Current Build parameters. -/
noncomputable def buildCallback (session : Nat) (application : Option (Slice U8)) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build setup wire credential view failure allocation
    erased reservePeer helper writer setup.hmac session application

/-- The typed Finish callback: the entry Finish stage with the actual Beacon agreement interpreter at the canonical concrete wire of the Codex typed handler, followed by the Current uniform projection. -/
noncomputable def finishCallback (exposed : Bool) (owner : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option Pqxdh.Bytes)) := fun before =>
  (fun result => (result.1, maskEntry result.2)) <$>
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
        challenge exposed)
      setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet).run before

local notation "quietOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer

/-- The callback-level entry family, dispatched by the actual raw adapter. -/
noncomputable def family (exposed : Bool) : Family n mlSource KemSK P
  | .inl (.inl coin) => quietOf (.inl (.inl coin)) trivial
  | .inl (.inr (.create edPin mlPin keyId)) => quietOf (.inl (.inr (.create edPin mlPin keyId))) trivial
  | .inl (.inr (.bundle owner)) => quietOf (.inl (.inr (.bundle owner))) trivial
  | .inl (.inr (.accept raw)) =>
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => pure none
      | some packet => RegistrationNativeRawAdapter.resultOption <$>
          acceptCallback setup checks representation created selected pairs publicKey challenge wire route reserveRegistration
            exposed packet
  | .inl (.inr (.build session payload)) => (fun result => RegistrationNativeRawAdapter.responseOption (buildReply result)) <$>
      buildCallback setup wire writer credential view failure allocation reservePeer erased helper session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))
  | .inl (.inr (.finish owner raw)) => RegistrationNativeRawAdapter.resultOption <$>
      finishCallback setup selected pairs publicKey challenge exposed owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | .inl (.inr (.hmac key message)) => quietOf (.inl (.inr (.hmac key message))) trivial
  | .inl (.inr (.hash bytes)) => quietOf (.inl (.inr (.hash bytes))) trivial
  | .inl (.inr (.serverSend keyId plaintext)) => quietOf (.inl (.inr (.serverSend keyId plaintext))) trivial
  | .inl (.inr (.serverRaw raw)) => quietOf (.inl (.inr (.serverRaw raw))) trivial
  | .inl (.inr (.beaconSend owner plaintext)) => quietOf (.inl (.inr (.beaconSend owner plaintext))) trivial
  | .inl (.inr (.beaconRaw owner raw)) => quietOf (.inl (.inr (.beaconRaw owner raw))) trivial
  | .inr (.serverSend keyId bytes oversized) => quietOf (.inr (.serverSend keyId bytes oversized)) trivial
  | .inr (.beaconSend owner bytes oversized) => quietOf (.inr (.beaconSend owner bytes oversized)) trivial

/-- The archival post interface (coins, public HMAC, public hash) runs the corresponding root-free quiet callbacks. -/
noncomputable def post : QueryImpl RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post
    (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl coin => quietOf (.inl (.inl coin)) trivial
  | .inr (.hmac key message) => quietOf (.inl (.inr (.hmac key message))) trivial
  | .inr (.hash bytes) => quietOf (.inl (.inr (.hash bytes))) trivial

/-- Indexed low callbacks run `family` in the mode selected by the Accept ordinal; post queries run `post`. -/
noncomputable def lowPost (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl (ordinal, query) => family setup checks representation created selected pairs publicKey challenge wire route reserveFrame
      writer credential view failure allocation reserveRegistration reservePeer erased helper
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, query))) query
  | .inr query => post setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query

/-- The ordinal-indexed template service: `lowPost` with the template Get oracle answered by the zero-root rendering. -/
noncomputable def service (selectedAccept : Nat) : Service n mlSource KemSK P :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow
    (lowPost setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper selectedAccept)

omit primitive in
theorem acceptCallback_run (exposed : Bool) (packet : registration.InitPacket) (before : State n mlSource KemSK P) :
    (acceptCallback setup checks representation created selected pairs publicKey challenge wire route reserveRegistration exposed
      packet).run before =
      (fun result => (result.1, maskEntry result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation
            created.seed selected pairs publicKey challenge exposed)
          setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
          mlSource.verify reserveRegistration packet).run before := rfl

omit primitive in
theorem finishCallback_run (exposed : Bool) (owner : Nat) (packet : Option registration.ResponsePacket)
    (before : State n mlSource KemSK P) :
    (finishCallback setup selected pairs publicKey challenge exposed owner packet).run before =
      (fun result => (result.1, maskEntry result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
            challenge exposed)
          setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet).run
          before := rfl

/-- Every quiet constructor is dispatched to the quiet stage. -/
theorem family_quiet (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query) :
    family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper exposed query =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet (n := n) setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer query rootFree := by
  rcases query with (coin | command) | refused
  · rfl
  · cases command with
    | accept raw => exact False.elim rootFree
    | build session payload => exact False.elim rootFree
    | finish owner raw => exact False.elim rootFree
    | _ => rfl
  · cases refused <;> rfl

/-- Entry value-request allowance of one low callback: one at Accept and at Finish, none elsewhere. -/
def valueCap : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Nat
  | .inl (.inr (.accept _)) => 1
  | .inl (.inr (.finish _ _)) => 1
  | _ => 0

/-- Entry value-request allowance of one indexed template query: `valueCap` on low callbacks, none on Get and post queries. -/
def serviceCap : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain → Nat
  | .inl (_, query) => valueCap query
  | .inr _ => 0

/-- Each low callback of the entry family issues at most one entry value request at Accept and at Finish and none otherwise. -/
theorem family_bound (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) :
    ((family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper exposed query).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) (valueCap query) := by
  rcases query with (coin | command) | refused
  · exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free setup checks representation created
      selected pairs publicKey challenge wire route reserveFrame writer _ (by trivial) before
  · cases command with
    | accept raw =>
      rcases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
        _ | packet
      · simp only [family, parsed, StateT.run_pure]
        apply isQueryBoundP_pure
      · simp only [family, parsed, StateT.run_map, acceptCallback_run, isQueryBoundP_map_iff]
        exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_bound _ _ _ _ _ _ _ _ packet before
    | build session payload =>
      simp only [family, StateT.run_map, isQueryBoundP_map_iff]
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_value_free _ _ _ _ _ _ _ _ _ _ _ _ _ before
    | finish owner raw =>
      simp only [family, StateT.run_map, finishCallback_run, isQueryBoundP_map_iff]
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_bound _ _ _ _ _ _ before
    | _ =>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer _ (by trivial) before
  · cases refused <;>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer _ (by trivial) before

/-- Each indexed template query of the entry service issues at most `serviceCap` entry value requests. -/
theorem service_bound (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P) :
    ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) (serviceCap query) := by
  rcases query with ⟨ordinal, query⟩ | (get | postQuery)
  · exact family_bound setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper _ query before
  · apply isQueryBoundP_pure
  · rcases postQuery with coin | (_ | _) <;>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer _ (by trivial) before

omit primitive in
private theorem quiet_settled (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (settled : Settled setup.source setup.hmac (before, state))
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P) ×
      PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet (n := n) setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run before)).run state)) :
    Settled setup.source setup.hmac (result.1.2, result.2) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real setup checks representation created selected
    pairs publicKey challenge wire route reserveFrame writer setup.source query rootFree before state] at supported
  obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
  obtain ⟨memo, prior, tabled⟩ := settled
  exact ⟨memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed setup checks representation
    created selected pairs publicKey challenge wire route reserveFrame writer setup.source setup.hmac memo query rootFree before reached
    prior called, tabled⟩

/-- Every low callback of the entry family under the real entry service keeps the entry invariant and the coupling of the entry table to a private memo cache, on every supported result. -/
theorem family_wellFormed (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (settled : Settled setup.source setup.hmac (before, state))
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P) ×
      PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
        failure allocation reserveRegistration reservePeer erased helper exposed query).run before)).run state)) :
    Settled setup.source setup.hmac (result.1.2, result.2) := by
  rcases query with (coin | command) | refused
  · exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer _
      (by trivial) before state settled result supported
  · cases command with
    | accept raw =>
      rcases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
        _ | packet
      · simp only [family, parsed, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst supported
        exact settled
      · simp only [family, parsed, StateT.run_map, acceptCallback_run, simulateQ_map, Functor.map_map] at supported
        obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
        obtain ⟨memo, prior, tabled⟩ := settled
        obtain ⟨cache, count⟩ := state
        simp only at tabled
        subst tabled
        have projected : Prod.map id Prod.fst reached ∈ support (Prod.map id Prod.fst <$>
            (simulateQ (realImpl setup.source)
              ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept setup.source setup.hmac
                (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation
                  created.seed selected pairs publicKey challenge exposed)
                setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
                mlSource.verify reserveRegistration packet).run before)).run (table setup.source memo.cache, count)) := by
          rw [support_map]
          exact ⟨reached, called, rfl⟩
        rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real _ _ _ _ _ _ _ _ packet memo before count
          prior.2.1] at projected
        obtain ⟨memoResult, memoCalled, same⟩ := mem_support_map_peel _ _ projected
        have value := congrArg Prod.fst same
        have tableSame := congrArg Prod.snd same
        simp only [Prod.map_fst, Prod.map_snd, id_eq] at value tableSame
        refine ⟨memoResult.2.1, ?_, tableSame⟩
        rw [show reached.1.2 = _ from congrArg Prod.snd value]
        exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed _ _ _ _ _ _ _ _ packet memo
          before memoResult prior memoCalled
    | build session payload =>
      simp only [family, buildCallback, StateT.run_map, simulateQ_map,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real, Functor.map_map] at supported
      obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
      obtain ⟨memo, prior, tabled⟩ := settled
      exact ⟨memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_wellFormed setup.source setup wire
        credential view failure allocation erased reservePeer helper writer setup.hmac session _ memo before reached prior called, tabled⟩
    | finish owner raw =>
      simp only [family, StateT.run_map, finishCallback_run, simulateQ_map, Functor.map_map] at supported
      obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
      obtain ⟨memo, prior, tabled⟩ := settled
      obtain ⟨cache, count⟩ := state
      simp only at tabled
      subst tabled
      have projected : Prod.map id Prod.fst reached ∈ support (Prod.map id Prod.fst <$>
          (simulateQ (realImpl setup.source)
            ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish setup.hmac
              (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
                challenge exposed)
              setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
              (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run
                before)).run (table setup.source memo.cache, count)) := by
        rw [support_map]
        exact ⟨reached, called, rfl⟩
      rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real _ _ _ _ _ _ memo before count
        prior.2.1] at projected
      obtain ⟨memoResult, memoCalled, same⟩ := mem_support_map_peel _ _ projected
      have value := congrArg Prod.fst same
      have tableSame := congrArg Prod.snd same
      simp only [Prod.map_fst, Prod.map_snd, id_eq] at value tableSame
      refine ⟨memoResult.2.1, ?_, tableSame⟩
      rw [show reached.1.2 = _ from congrArg Prod.snd value]
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed setup.source _ _ _ _ _ _ memo
        before memoResult prior memoCalled
    | _ =>
      exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer _
        (by trivial) before state settled result supported
  · cases refused <;>
      exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer _
        (by trivial) before state settled result supported

/-- Every indexed template query of the entry service under the real entry service keeps the settled entry invariant on every supported result; Get changes nothing. -/
theorem service_wellFormed (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (settled : Settled setup.source setup.hmac (before, state))
    (result : ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Range query ×
      State n mlSource KemSK P) × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
        failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run before)).run state)) :
    Settled setup.source setup.hmac (result.1.2, result.2) := by
  rcases query with ⟨ordinal, query⟩ | (get | postQuery)
  · exact family_wellFormed setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper _ query before state settled result supported
  · change result ∈ support ((simulateQ (realImpl setup.source)
      (pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots before, before) : OracleComp EntrySpec _)).run state)
      at supported
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact settled
  · rcases postQuery with coin | postQuery
    · exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        (.inl (.inl coin)) trivial before state settled result supported
    · cases postQuery with
      | hmac key message =>
        exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
          (.inl (.inr (.hmac key message))) trivial before state settled result supported
      | hash bytes =>
        exact quiet_settled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
          (.inl (.inr (.hash bytes))) trivial before state settled result supported

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- Per-callback relational coupling target: from jointly related states, the entry family under the real entry service and the Codex indexed service under the uniform-root service have a coupling with equal replies whose poststates are again jointly related. -/
def FamilyReal (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  ∀ (ordinal : Nat) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache),
    Joint setup.source setup.hmac (before, state) (codex, cache) →
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ (realImpl setup.source)
        ((family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
          failure allocation reserveRegistration reservePeer erased helper
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, query))) query).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inl (ordinal, query))).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Joint setup.source setup.hmac (left.1.2, left.2) (right.1.2, right.2))

/-- Post-interface relational coupling target of the entry service against the Codex indexed service, in the shape of `FamilyReal`. -/
def PostReal (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain) : Prop :=
  ∀ (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache),
    Joint setup.source setup.hmac (before, state) (codex, cache) →
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ (realImpl setup.source)
        ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
          failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inr query))).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inr (.inr query))).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Joint setup.source setup.hmac (left.1.2, left.2) (right.1.2, right.2))

/-- The relational coupling holds for every quiet constructor, with no premise beyond the joint relation: both sides are images of the same root-free quiet run. -/
theorem family_real_quiet (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query) :
    FamilyReal (n := n) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept query := by
  intro ordinal before state codex cache joint
  obtain ⟨memo, history, prior, codexState, tabled, cached⟩ := joint
  simp only at codexState cached
  subst codexState cached
  rw [family_quiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper _ query rootFree,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real setup checks representation created selected
      pairs publicKey challenge wire route reserveFrame writer setup.source query rootFree before state,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_uniform setup checks representation created selected
      pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept ordinal query rootFree memo.roots history before memo.cache]
  apply OracleComp.ProgramLogic.Relational.relTriple_map
  apply OracleComp.ProgramLogic.Relational.relTriple_refl_of_mem_support
  intro reached called
  exact ⟨rfl, memo, history, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer setup.source setup.hmac memo query rootFree
    before reached prior called, rfl, tabled, rfl⟩

end Family

#guard_full_output_values family excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values family includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive,
  RegistrationNativeWire.readInit, RegistrationNativeWire.readResponse, RegistrationNativeRawAdapter.application,
  RegistrationNativeRawAdapter.resultOption, RegistrationNativeRawAdapter.responseOption,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld]
#guard_full_output_values lowPost excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native]
#guard_full_output_values service excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native]
#guard_full_output_values service includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered, family, post,
  RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed]
#guard_full_output_values family_bound includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_bound,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_bound,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_value_free,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free]
#guard_full_output_values family_wellFormed includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_wellFormed,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed]
#guard_full_output_values family_real_quiet includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_uniform,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed, family_quiet]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Family
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Service
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.maskEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.maskEntry
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.wellFormed_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.wellFormed_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Settled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Joint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.joint_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.joint_settled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.lowPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.lowPost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.valueCap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.valueCap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.serviceCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.serviceCap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_wellFormed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_wellFormed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.FamilyReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.FamilyReal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.PostReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.PostReal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_start_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_start_joint
