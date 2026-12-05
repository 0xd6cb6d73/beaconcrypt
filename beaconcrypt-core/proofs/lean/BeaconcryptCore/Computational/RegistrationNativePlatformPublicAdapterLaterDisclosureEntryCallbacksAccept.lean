-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! Executable entry-valued Server Accept callback and its exact coupling to the private root-reference Current memo.

The entry Accept callback runs the unchanged root-reference Current client `RootReferenceCurrent.typedAccept` on the root-free entry state. Its presence leaves are the executable `EntryCallbacksMemo.receive`; its non-presence agreement queries run an arbitrary agreement interpreter on the root-free tail of the state (World, Beacon owners, parsed counter, platform and KEM provider), lifted without value requests; retention is the actual replay-aware `EntryCallbacksState.retained`; the stored pin is read purely from the frontend (the dc5 pin is not a hash program); Init authentication is the actual World authentication `RegistrationWorldAuthentication.begin` on the record World (wrapped in the irreducible `authenticate`, whose value is `authenticate_run`, so that elaboration never unfolds the extracted executor); reservation runs on the platform. `agreementTail` is the concrete agreement interpreter: it records the agreement request in the World request log and interprets the actual Word primitive routing with native conversion/DH on the role backend and the early ordinary-KEM provider.

`accept_real` shows that, under the real entry service of the root-derivation hybrid started from the entry-table image of the private root cache, the entry Accept run is the exact image of the run of the private memo Current handler `RootReferenceCurrentMemo.handler` on the corresponding memo-side state, with the same agreement and side programs. Every authentication, replay, reservation, agreement, refusal and retention branch is retained; the only state premise is the cache-graph coupling of the previous stages. `accept_cold` is the instance from the literal cold entry state, with no premise. `accept_wellFormed` derives the entry invariant on every supported memo result (retained references are covered through the memo-side driver receipt), and `accept_bound` shows that one Accept issues at most one entry value request; an Accept whose prefetched entry is never consumed by a Build still counts here. The World uniform-accounting mask of the native ambient is not part of this layer, following the memo Current handler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept
open PqxdhSecretInputKdf (HmacSha512 RootOutput extract expandRoot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhCorrelatedExpand (RootOracle)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries lookup remember WellFormed Coupled)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec receive image table realImpl
  settled Lens enter leave OtherFrame newKeys)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The root-free tail of the entry state seen by the non-presence agreement and side interpreters. -/
structure Tail (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  world : RegistrationServerRootCompiler.Local n
  beacons : RegistrationNativeBeaconFrontend.State mlSource
  parsedAccepts : Nat
  platform : P
  provider : RegistrationNativeSecretWordKemProvider.State KemSK

/-- The tail of an entry state. -/
def tail (before : State n mlSource KemSK P) : Tail n mlSource KemSK P :=
  ⟨before.world, before.beacons, before.parsedAccepts, before.platform, before.provider⟩

/-- The lens from the root-free remainder to the tail; it never writes the root-reference frontend. -/
def tailLens : Lens n mlSource KemSK P (Tail n mlSource KemSK P) where
  view part := ⟨part.world, part.beacons, part.parsedAccepts, part.platform, part.provider⟩
  put part value := ⟨part.front, value.world, value.beacons, value.parsedAccepts, value.platform, value.provider⟩
  view_put _ _ := rfl
  put_view _ := rfl
  put_put _ _ _ := rfl

/-- An entry agreement interpreter from a tail-level ProbComp interpreter; it issues no entry value request. -/
noncomputable def liftOld (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) :
    QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)) := fun query before =>
  (fun result => (result.1, leave tailLens before result.2)) <$>
    OracleComp.liftComp ((old query).run (enter tailLens before)) EntrySpec

section Agreement
variable {ι : Type} {base : OracleSpec ι}

/-- The actual Word primitive routing on the tail: native conversion/DH on the Server role backend, the early ordinary-KEM provider (encapsulation through it iff `exposed`, otherwise genuine literal encapsulation), and no root reply (the driver intercepts root completion before any root primitive). -/
noncomputable def kernelTail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (Tail n mlSource KemSK P) ProbComp)
  | .inl (.inl query) => fun before => (fun result => (result.1, { before with world :=
      { before.world with auxiliary := result.2 } })) <$>
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query).run before.world.auxiliary
  | .inl (.inr (.inr key)) => if exposed then fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inr key))).run before.provider
    else StateT.lift (Prod.map id Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | .inl (.inr query) => fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr query)).run before.provider
  | .inr _ => pure .None

/-- The concrete tail-level Server agreement interpreter: the World request log records the agreement request, then the actual Word primitive routing runs on the tail. -/
noncomputable def agreementTail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp) := fun query before =>
  (simulateQ (kernelTail setup checks representation seed selected pairs publicKey challenge exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run
      { before with world := { before.world with requests :=
        before.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }

/-- The executable entry agreement interpreter of Accept. -/
noncomputable def agreementOld (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)) :=
  liftOld (agreementTail setup checks representation seed selected pairs publicKey challenge exposed)

end Agreement

section Side
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}

/-- Actual World authentication of an Init packet against a pin: `RegistrationWorldAuthentication.begin` on the record World, with the remaining Server World coordinates unchanged (the shape of `RegistrationNativePlatformSourceAccept.authenticate`). It is irreducible so that elaboration never unfolds the extracted authentication executor; `authenticate_run` states its value. -/
@[irreducible] noncomputable def authenticate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    StateT (RegistrationServerRootCompiler.Local n) ProbComp
      (RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication)) :=
  fun world => (fun result => (result.1, { world with world := (result.2, world.world.2) })) <$>
    (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run world.world.1

/-- The value of the World authentication step. -/
theorem authenticate_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (world : RegistrationServerRootCompiler.Local n) :
    (authenticate setup codec route verify pin packet).run world =
      (fun result => (result.1, { world with world := (result.2, world.world.2) })) <$>
        (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run world.world.1 := by
  unfold authenticate
  rfl

/-- Executable Current side queries on the entry state: frontend view, parsed counter, the pure stored pin, actual World authentication on the record World and platform reservation. -/
noncomputable def side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .view => fun before => pure (⟨before.front.control, before.front.consumed⟩, before)
  | .tick => fun before => pure ((), { before with parsedAccepts := before.parsedAccepts + 1 })
  | .pin => fun before => pure (.ok (.Some before.front.pin), before)
  | .authenticate pin packet => fun before => (fun result => (result.1, { before with world := result.2 })) <$>
      OracleComp.liftComp ((authenticate setup codec route verify pin packet).run before.world) EntrySpec
  | .reserve => fun before => (fun result => (result.1, { before with platform := result.2 })) <$>
      OracleComp.liftComp (reserveRegistration.run before.platform) EntrySpec

/-- The same side queries on the tail, for the memo-side handler; the stored frontend `front` supplies the pure pin. -/
noncomputable def sideTail (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (Tail n mlSource KemSK P) ProbComp)
  | .view => fun before => pure (⟨front.control, front.consumed⟩, before)
  | .tick => fun before => pure ((), { before with parsedAccepts := before.parsedAccepts + 1 })
  | .pin => fun before => pure (.ok (.Some front.pin), before)
  | .authenticate pin packet => fun before => (fun result => (result.1, { before with world := result.2 })) <$>
      (authenticate setup codec route verify pin packet).run before.world
  | .reserve => fun before => (fun result => (result.1, { before with platform := result.2 })) <$>
      reserveRegistration.run before.platform

/-- The executable entry interpreter of the root-reference Current interface. -/
noncomputable def acceptHandler (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl (.inl query) => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler source hmac
      (liftOld old) query
  | .inl (.inr ready) => fun before =>
      OracleComp.liftComp ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run
        before) EntrySpec
  | .inr query => side setup codec route verify reserveRegistration query

/-- The executable entry Server Accept callback. -/
noncomputable def accept (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option Nat)) :=
  simulateQ (acceptHandler source hmac old setup codec route verify reserveRegistration)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- The actual private memo Current Accept with the same agreement and side programs, on the memo-side state; `front` is the stored frontend supplying the pure pin. -/
noncomputable def memoAccept (hmac : HmacSha512) (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
      ProbComp (RustM (Option Nat)) :=
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler (World := Unit) hmac old
    (sideTail front setup codec route verify reserveRegistration))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

end Side

/-- The memo-side start state: the private memo, the root-free token store (the entry frontend) and the tail. -/
def start (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P) :=
  (memo, (before.front, tail before))

/-- The entry state determined by a memo-side state reached from `start before memo`: frontend from the token store, tail fields, entry table the image of the reached root cache, and the newly recorded keys added in flight. -/
def joint (source : FixedHkdfSha512NoSaltSource) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P)) :
    State n mlSource KemSK P :=
  ⟨after.2.1, after.2.2.world, after.2.2.beacons, after.2.2.parsedAccepts, after.2.2.platform, after.2.2.provider,
    image source after.1.cache, newKeys memo.used after.1.used ++ before.inFlight⟩

/-! ### Lifted ProbComp work under the entry service -/

private theorem real_lift {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (realImpl source) (OracleComp.liftComp work EntrySpec)).run state = (fun result => (result, state)) <$> work := by
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (realImpl source) (fun coin => realImpl source (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin, bind_map_left]
    exact bind_congr fun reply => ih reply

/-- Every lifted tail-level agreement interpreter satisfies the per-query frame law of the driver lift. -/
theorem liftOld_frame (source : FixedHkdfSha512NoSaltSource)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) :
    OtherFrame source tailLens (liftOld old) old := by
  intro query before cache count
  change Prod.map id Prod.fst <$> (simulateQ (realImpl source)
      ((fun result => (result.1, leave tailLens before result.2)) <$>
        OracleComp.liftComp ((old query).run (enter tailLens before)) EntrySpec)).run (cache, count) = _
  rw [simulateQ_map, StateT.run_map, real_lift, Functor.map_map, Functor.map_map]
  rfl


/-- The concrete entry agreement interpreter satisfies the frame law against the same tail-level interpreter. -/
theorem agreement_frame {ι : Type} {base : OracleSpec ι} (source : FixedHkdfSha512NoSaltSource)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    OtherFrame source (tailLens (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P))
      (agreementOld setup checks representation seed selected pairs publicKey challenge exposed)
      (agreementTail setup checks representation seed selected pairs publicKey challenge exposed) :=
  liftOld_frame source _

/-! ### Counter-free real service and flattening -/

private noncomputable def cachedImpl (source : FixedHkdfSha512NoSaltSource) :
    QueryImpl EntrySpec (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) +
    (fun point => StateT.mk fun cache => match cache point with
      | some answer => Pure.pure (answer, cache)
      | none => do
          let answer ← fromRoot source <$> ($ᵗ RootOutput)
          Pure.pure (answer, cache.cacheQuery point answer) :
      QueryImpl (PqxdhCorrelatedExtractFamily.Message →ₒ Output)
        (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp))

private theorem real_step (source : FixedHkdfSha512NoSaltSource) (query : EntrySpec.Domain)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    Prod.map id Prod.fst <$> (realImpl source query).run state = (cachedImpl source query).run state.1 := by
  rcases query with coin | point
  · rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin]
    simp [cachedImpl]
  · cases hit : state.1 point with
    | some answer =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_hit _ _ _ answer hit]
      simp [cachedImpl, hit]
    | none =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_miss _ _ _ hit]
      simp [cachedImpl, hit]

private theorem real_cached {α : Type} (source : FixedHkdfSha512NoSaltSource) (work : OracleComp EntrySpec α)
    (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) (count : ℕ) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) work).run (cache, count) =
      (simulateQ (cachedImpl source) work).run cache :=
  map_run_simulateQ_eq_of_query_map_eq (realImpl source) (cachedImpl source) Prod.fst
    (fun query state => real_step source query state) work (cache, count)

private theorem cached_lift {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) :
    (simulateQ (cachedImpl source) (OracleComp.liftComp work EntrySpec)).run cache = (fun result => (result, cache)) <$> work := by
  rw [← real_cached source _ cache 0, real_lift, Functor.map_map]
  rfl

private def flat {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ : Type}
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) (inner : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) :
    QueryImpl spec₁ (StateT (σ × τ) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ outer ((inner query).run before.1)).run before.2

private theorem flat_run {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ α : Type}
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) (inner : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (work : OracleComp spec₁ α) (first : σ) (second : τ) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ outer ((simulateQ inner work).run first)).run second =
      (simulateQ (flat outer inner) work).run (first, second) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    change _ = ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ outer ((inner query).run first)).run second) >>= _
    rw [bind_map_left]
    exact bind_congr fun reply => ih reply.1.1 reply.1.2 reply.2

private theorem map_congr_support {α β : Type} (work : ProbComp α) (left right : α → β)
    (same : ∀ value ∈ support work, left value = right value) : left <$> work = right <$> work := by
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support work fun value found => by simp only [Function.comp_apply, same value found]

private theorem receive_cached (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (coupled : Coupled source memo.cache before.entries) :
    (simulateQ (cachedImpl source) ((receive source hmac selected).run before)).run (table source memo.cache) =
      (fun result => ((result.1, settled source selected result.2 before), table source result.2.cache)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo := by
  rw [← real_cached source _ _ 0]
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_real source hmac selected memo
    before 0 coupled

/-! ### Memo-side support facts -/

private theorem source_support (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) ∧
      ∃ actual, actual ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac
          (key selected.1 selected.2)).run memo.cache) ∧
        result = (true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo
          (key selected.1 selected.2) actual)) ∨
    (¬RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) ∧
      result = (false, memo)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source at supported
  simp only [StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · simp only [admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    exact Or.inl ⟨admitted, actual, called, same.symm⟩
  · simp only [admitted, ite_false, mem_support_pure_iff] at supported
    exact Or.inr ⟨admitted, supported⟩

/-- Actual one-use retention never changes the stored pin. -/
private theorem retained_pin (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (result : RustM (Option Nat) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run store)) :
    result.2.pin = store.pin := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained at supported
  simp only [StateT.run] at supported
  split at supported
  all_goals rw [mem_support_pure_iff] at supported
  all_goals subst supported
  · rfl
  · rfl
  · rename_i reply after retained
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retained
    split at retained
    all_goals cases retained
    all_goals rfl


/-! ### The projection from memo-side states to entry states -/

/-- The start state projects to the entry state itself when the entry table is the image of the root cache. -/
theorem joint_start (source : FixedHkdfSha512NoSaltSource) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (coupled : Coupled source memo.cache before.entries) :
    joint source before memo (start before memo) = before := by
  have empty : newKeys memo.used memo.used = [] :=
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append memo.used []
  have same : image source memo.cache = before.entries :=
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.coupled_iff source memo.cache
      before.entries).mp coupled).symm
  show State.mk before.front before.world before.beacons before.parsedAccepts before.platform before.provider
    (image source memo.cache) (newKeys memo.used memo.used ++ before.inFlight) = before
  rw [empty, List.nil_append, same]

private def project (source : FixedHkdfSha512NoSaltSource) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P)) :
    State n mlSource KemSK P × (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache :=
  (joint source before memo after, table source after.1.cache)

private def Inv (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P)) : Prop :=
  (∃ fresh, after.1.used = fresh ++ memo.used) ∧ after.2.1.pin = before.front.pin

private theorem settled_joint (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (grown : ∃ fresh, current.1.used = fresh ++ memo.used)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run current.1)) :
    settled source selected result.2 (joint source before memo current) = joint source before memo (result.2, current.2) := by
  rcases source_support hmac selected current.1 result supported with ⟨admitted, actual, called, rfl⟩ | ⟨refused, rfl⟩
  · obtain ⟨fresh, grown⟩ := grown
    have entries := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_coupled source hmac
      (key selected.1 selected.2) current.1.cache (joint source before memo current) actual (fun _ => rfl) called
    have recent : newKeys memo.used (key selected.1 selected.2 :: (fresh ++ memo.used)) = key selected.1 selected.2 :: fresh :=
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append memo.used
        (key selected.1 selected.2 :: fresh)
    have older : newKeys memo.used (fresh ++ memo.used) = fresh :=
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append memo.used fresh
    have roots : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated current.1
        (key selected.1 selected.2) actual).roots (key selected.1 selected.2) = actual.1 := by
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, Function.update_self]
    show (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then _ else _) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true admitted), roots]
    change (⟨current.2.1, current.2.2.world, current.2.2.beacons, current.2.2.parsedAccepts, current.2.2.platform,
        current.2.2.provider,
        (remember (key selected.1 selected.2) (fromRoot source (RegistrationBoundSource.rootValue actual.1))
          (joint source before memo current)).entries,
        key selected.1 selected.2 :: (newKeys memo.used current.1.used ++ before.inFlight)⟩ : State n mlSource KemSK P) =
      ⟨current.2.1, current.2.2.world, current.2.2.beacons, current.2.2.parsedAccepts, current.2.2.platform,
        current.2.2.provider, image source actual.2,
        newKeys memo.used (key selected.1 selected.2 :: current.1.used) ++ before.inFlight⟩
    rw [funext entries, grown, recent, older]
    rfl
  · show (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then _ else _) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false refused)]

private theorem retained_joint (source : FixedHkdfSha512NoSaltSource) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P)) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run
        (joint source before memo current) =
      (fun actual => (actual.1, joint source before memo (current.1, (actual.2, current.2.2)))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run current.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run,
    show (joint source before memo current).front = current.2.1 from rfl]
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready current.2.1 with
  | ok returned =>
    rcases returned with ⟨handle, front⟩
    simp only [map_pure]
    rfl
  | fail error => simp only [map_pure]
  | div => simp only [map_pure]


section Coupling
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}

private theorem handler_side {S : Type} (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (moving : query ≠ .view)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit S) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler (World := Unit) hmac other side
      (.inr query)).run current =
      (fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$> (side query).run current.2.2 := by
  cases query
  case view => exact (moving rfl).elim
  all_goals rfl

private theorem inv_step (hmac : HmacSha512) (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (prior : Inv before memo current)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler
      (World := Unit) hmac old (sideTail before.front setup codec route verify reserveRegistration) query).run current)) :
    Inv before memo result.2 := by
  obtain ⟨⟨fresh, grown⟩, pinned⟩ := prior
  rcases query with ((selected | oldQuery) | ready) | boundaryQuery
  · change result ∈ support ((fun actual => (actual.1, (actual.2, current.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run current.1) at supported
    rw [support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    rcases source_support hmac selected current.1 actual called with ⟨_, root, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨⟨key selected.1 selected.2 :: fresh, by
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, grown,
          List.cons_append]⟩, pinned⟩
    · exact ⟨⟨fresh, grown⟩, pinned⟩
  · change result ∈ support ((fun actual => (actual.1, (current.1, actual.2))) <$>
      ((fun actual => (actual.1, (current.2.1, actual.2))) <$> (old oldQuery).run current.2.2)) at supported
    rw [Functor.map_map, support_map] at supported
    obtain ⟨actual, _called, rfl⟩ := supported
    exact ⟨⟨fresh, grown⟩, pinned⟩
  · change result ∈ support ((fun actual => (actual.1, (current.1, (actual.2, current.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run current.2.1) at supported
    rw [support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    exact ⟨⟨fresh, grown⟩, (retained_pin ready current.2.1 actual called).trans pinned⟩
  · cases boundaryQuery
    case view =>
      change result ∈ support (pure (⟨current.2.1.control, current.2.1.consumed⟩, current) : ProbComp _) at supported
      rw [mem_support_pure_iff] at supported
      subst supported
      exact ⟨⟨fresh, grown⟩, pinned⟩
    case tick =>
      change result ∈ support ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
        (sideTail before.front setup codec route verify reserveRegistration .tick).run current.2.2) at supported
      rw [support_map] at supported
      obtain ⟨actual, _called, rfl⟩ := supported
      exact ⟨⟨fresh, grown⟩, pinned⟩
    case pin =>
      change result ∈ support ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
        (sideTail before.front setup codec route verify reserveRegistration .pin).run current.2.2) at supported
      rw [support_map] at supported
      obtain ⟨actual, _called, rfl⟩ := supported
      exact ⟨⟨fresh, grown⟩, pinned⟩
    case authenticate pin packet =>
      rw [handler_side hmac old (sideTail before.front setup codec route verify reserveRegistration)
        (.authenticate pin packet) (fun impossible => nomatch impossible) current, support_map] at supported
      obtain ⟨actual, _called, rfl⟩ := supported
      exact ⟨⟨fresh, grown⟩, pinned⟩
    case reserve =>
      change result ∈ support ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
        (sideTail before.front setup codec route verify reserveRegistration .reserve).run current.2.2) at supported
      rw [support_map] at supported
      obtain ⟨actual, _called, rfl⟩ := supported
      exact ⟨⟨fresh, grown⟩, pinned⟩

private theorem project_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (prior : Inv before memo current) :
    Prod.map id (project source before memo) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler
        (World := Unit) hmac old (sideTail before.front setup codec route verify reserveRegistration) query).run current =
      (flat (cachedImpl source) (acceptHandler source hmac old setup codec route verify reserveRegistration) query).run
        (project source before memo current) := by
  rcases query with ((selected | oldQuery) | ready) | boundaryQuery
  · change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (actual.2, current.2))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run current.1) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (cachedImpl source) ((receive source hmac selected).run (joint source before memo current))).run
          (table source current.1.cache)
    rw [receive_cached source hmac selected current.1 _ (fun _ => rfl), Functor.map_map, Functor.map_map]
    exact map_congr_support _ _ _ fun result found => by
      simp only [Prod.map, id_eq, project, settled_joint source hmac before memo selected current prior.1 result found]
  · change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, actual.2))) <$>
        ((fun actual => (actual.1, (current.2.1, actual.2))) <$> (old oldQuery).run current.2.2)) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (cachedImpl source) ((fun result => (result.1, leave tailLens (joint source before memo current) result.2)) <$>
          OracleComp.liftComp ((old oldQuery).run (enter tailLens (joint source before memo current))) EntrySpec)).run
            (table source current.1.cache)
    rw [simulateQ_map, StateT.run_map, cached_lift]
    simp only [Functor.map_map]
    rfl
  · change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, (actual.2, current.2.2)))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run current.2.1) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (cachedImpl source) (OracleComp.liftComp
          ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run
            (joint source before memo current)) EntrySpec)).run (table source current.1.cache)
    rw [cached_lift, retained_joint]
    simp only [Functor.map_map]
    rfl
  · cases boundaryQuery
    case view =>
      change Prod.map id (project source before memo) <$>
          (pure ((⟨current.2.1.control, current.2.1.consumed⟩ :
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View), current) : ProbComp _) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) (pure ((⟨current.2.1.control, current.2.1.consumed⟩ :
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View),
            joint source before memo current) : OracleComp EntrySpec _)).run (table source current.1.cache)
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
    case tick =>
      change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
          (pure ((), { current.2.2 with parsedAccepts := current.2.2.parsedAccepts + 1 }) : ProbComp _)) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) (pure ((), { joint source before memo current with
            parsedAccepts := (joint source before memo current).parsedAccepts + 1 }) : OracleComp EntrySpec _)).run
              (table source current.1.cache)
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
    case pin =>
      change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
          (pure ((.ok (.Some before.front.pin) : RustM (core.option.Option session.ServerAuthenticationPin)),
            current.2.2) : ProbComp _)) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) (pure ((.ok (.Some current.2.1.pin) :
            RustM (core.option.Option session.ServerAuthenticationPin)),
            joint source before memo current) : OracleComp EntrySpec _)).run (table source current.1.cache)
      rw [prior.2]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
    case authenticate pin packet =>
      change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
          ((fun result => (result.1, { current.2.2 with world := result.2 })) <$>
            (authenticate setup codec route verify pin packet).run current.2.2.world)) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) ((fun result => (result.1, { joint source before memo current with
            world := result.2 })) <$>
            OracleComp.liftComp ((authenticate setup codec route verify pin packet).run
              (joint source before memo current).world) EntrySpec)).run (table source current.1.cache)
      rw [simulateQ_map, StateT.run_map, cached_lift]
      simp only [Functor.map_map]
      rfl
    case reserve =>
      change Prod.map id (project source before memo) <$> ((fun actual => (actual.1, (current.1, (current.2.1, actual.2)))) <$>
          ((fun result => (result.1, { current.2.2 with platform := result.2 })) <$>
            reserveRegistration.run current.2.2.platform)) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) ((fun result => (result.1, { joint source before memo current with
            platform := result.2 })) <$>
            OracleComp.liftComp (reserveRegistration.run (joint source before memo current).platform) EntrySpec)).run
              (table source current.1.cache)
      rw [simulateQ_map, StateT.run_map, cached_lift]
      simp only [Functor.map_map]
      rfl

/-- Exact coupling of the whole entry Current interface: for every Current client, under the real entry service from a coupled state, the entry run is the image of the actual memo Current run with the same agreement and side programs. -/
theorem current_real {α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source)
        ((simulateQ (acceptHandler source hmac old setup codec route verify reserveRegistration) work).run before)).run
          (table source memo.cache, count) =
      (fun result => ((result.1, joint source before memo result.2), table source result.2.1.cache)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler (World := Unit) hmac old
          (sideTail before.front setup codec route verify reserveRegistration)) work).run (start before memo) := by
  rw [real_cached]
  have flattened := flat_run (cachedImpl source) (acceptHandler source hmac old setup codec route verify reserveRegistration)
    work before (table source memo.cache)
  have initial : project source before memo (start before memo) = (before, table source memo.cache) := by
    simp only [project, joint_start source before memo coupled]
    rfl
  have simulated := map_run_simulateQ_eq_of_query_map_eq_inv'
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler (World := Unit) hmac old
      (sideTail before.front setup codec route verify reserveRegistration))
    (flat (cachedImpl source) (acceptHandler source hmac old setup codec route verify reserveRegistration))
    (Inv before memo) (project source before memo)
    (fun query current prior result supported =>
      inv_step hmac old setup codec route verify reserveRegistration before memo query current prior result supported)
    (fun query current prior =>
      project_step source hmac old setup codec route verify reserveRegistration before memo query current prior)
    work (start before memo) ⟨⟨[], rfl⟩, rfl⟩
  rw [initial] at simulated
  calc (simulateQ (cachedImpl source)
        ((simulateQ (acceptHandler source hmac old setup codec route verify reserveRegistration) work).run before)).run
          (table source memo.cache)
      = (fun result => ((result.1, result.2.1), result.2.2)) <$> ((fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source)
            ((simulateQ (acceptHandler source hmac old setup codec route verify reserveRegistration) work).run before)).run
              (table source memo.cache)) := by
        simp only [Functor.map_map, Prod.mk.eta, id_map']
    _ = _ := by
        rw [flattened, ← simulated, Functor.map_map]
        rfl

/-- Main Accept coupling: the executable entry Accept callback under the real entry service is the exact image of the actual private memo Current Accept, retaining every authentication, replay, reservation, agreement, refusal and retention branch. The only state premise is the cache-graph coupling. -/
theorem accept_real (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source)
        ((accept source hmac old setup codec route verify reserveRegistration packet).run before)).run
          (table source memo.cache, count) =
      (fun result => ((result.1, joint source before memo result.2), table source result.2.1.cache)) <$>
        (memoAccept hmac old before.front setup codec route verify reserveRegistration packet).run (start before memo) :=
  current_real source hmac old setup codec route verify reserveRegistration _ memo before count coupled

/-- From the literal cold entry state, whose entry table and histories are empty, the real entry service starts at the empty table and the entry Accept is the image of the memo Accept from the cold memo; no coupling premise remains. -/
theorem accept_cold (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : RegistrationServerRootCompiler.Local n)
    (beacons : RegistrationNativeBeaconFrontend.State mlSource) (parsedAccepts : Nat)
    (platform : P) (provider : RegistrationNativeSecretWordKemProvider.State KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source)
        ((accept source hmac old setup codec route verify reserveRegistration packet).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world beacons
            parsedAccepts platform provider))).run (∅, 0) =
      (fun result => ((result.1, joint source
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world beacons
            parsedAccepts platform provider)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots) result.2),
          table source result.2.1.cache)) <$>
        (memoAccept hmac old ⟨control, pin, consumed, [], ()⟩ setup codec route verify reserveRegistration packet).run
          (start (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world
            beacons parsedAccepts platform provider) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots)) :=
  accept_real source hmac old setup codec route verify reserveRegistration packet _ _ 0
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold_wellFormed source hmac roots
      control pin consumed world beacons parsedAccepts platform provider).2.1

/-- The memo-side Accept run only prefixes newly recorded keys to the memo history and keeps the stored pin. -/
theorem accept_extends (hmac : HmacSha512) (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (result : RustM (Option Nat) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (supported : result ∈ support ((memoAccept hmac old before.front setup codec route verify reserveRegistration packet).run (start before memo))) :
    (∃ fresh, result.2.1.used = fresh ++ memo.used) ∧ result.2.2.1.pin = before.front.pin :=
  simulateQ_run_preserves_inv_of_query _ (Inv before memo)
    (fun query current prior result supported =>
      inv_step hmac old setup codec route verify reserveRegistration before memo query current prior result supported)
    _ (start before memo) ⟨⟨[], rfl⟩, rfl⟩ result supported

private theorem glued_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (result : RustM (Option Nat) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (prior : WellFormed source hmac memo before)
    (kept : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.WellFormed hmac result.2)
    (grown : ∃ fresh, result.2.1.used = fresh ++ memo.used) :
    WellFormed source hmac result.2.1 (joint source before memo result.2) := by
  obtain ⟨fresh, grown⟩ := grown
  refine ⟨kept.1, fun _ => rfl, kept.2, ?_⟩
  intro active recorded
  change active ∈ newKeys memo.used result.2.1.used ++ before.inFlight at recorded
  rw [grown, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append] at recorded
  rw [grown]
  rcases List.mem_append.mp recorded with recent | older
  · exact List.mem_append_left _ recent
  · exact List.mem_append_right _ (prior.2.2.2 active older)

/-- Every supported actual memo Accept result gives a well-formed entry state. Retained references are covered through the memo-side driver receipt (`RootReferenceRetainMemo.client`), and every in-flight key stays recorded. -/
theorem accept_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (result : RustM (Option Nat) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State Unit (Tail n mlSource KemSK P))
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support ((memoAccept hmac old before.front setup codec route verify reserveRegistration packet).run (start before memo))) :
    WellFormed source hmac result.2.1 (joint source before memo result.2) :=
  glued_wellFormed source hmac memo before result prior
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.typedAccept hmac old _ packet _ result
      ⟨prior.1, prior.2.2.1⟩ supported)
    (accept_extends hmac old setup codec route verify reserveRegistration packet memo before result supported).1

end Coupling


/-! ### Entry value requests -/

private def RetainRoot : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec.Domain → Prop
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot query
  | .inr _ => False

private instance : DecidablePred RetainRoot := fun query => by
  cases query <;> dsimp only [RetainRoot] <;> infer_instance

private def Presence : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain → Prop
  | .inl query => RetainRoot query
  | .inr _ => False

private instance : DecidablePred Presence := fun query => by
  cases query <;> dsimp only [Presence] <;> infer_instance

private theorem client_roots (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated).IsQueryBoundP
      RetainRoot 1 := by
  have driven : (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).IsQueryBoundP
        RetainRoot 1 := by
    refine IsQueryBoundP.simulateQ_of_step (p := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot)
      ?_ (fun query _ => ?_) (fun query outside => ?_)
    · unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission
      split
      · exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots _ _
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift, isQueryBoundP_query_iff]
      intro _
      exact Nat.one_pos
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift, isQueryBoundP_query_iff]
      exact fun inside => (outside inside).elim
  have finished : ∀ entry, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry).IsQueryBoundP
      RetainRoot 0 := by
    intro entry
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
    · simp only [isQueryBoundP_query_iff]
      exact fun impossible => impossible.elim
    · exact isQueryBoundP_pure _ _ _
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client
  simpa only [Nat.add_zero] using isQueryBoundP_bind driven (fun entry _ => finished entry)

private theorem boundary_quiet (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request).IsQueryBoundP Presence 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff]
  exact fun impossible => impossible.elim

private theorem quiet_then {β : Type} (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec β)
    (rest : ∀ reply, (next reply).IsQueryBoundP Presence 1) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request >>= next).IsQueryBoundP
      Presence 1 := by
  simpa only [Nat.zero_add] using isQueryBoundP_bind (boundary_quiet request) (fun reply _ => rest reply)

private theorem begin_presence (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated).IsQueryBoundP Presence 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  apply quiet_then
  intro before
  split
  · exact isQueryBoundP_pure _ _ _
  · refine IsQueryBoundP.simulateQ_of_step (client_roots _ _ _) (fun query _ => ?_) (fun query outside => ?_)
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, isQueryBoundP_query_iff]
      intro _
      exact Nat.one_pos
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, isQueryBoundP_query_iff]
      exact fun inside => (outside inside).elim

private theorem typedAccept_presence (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet).IsQueryBoundP Presence 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
  apply quiet_then
  intro _
  apply quiet_then
  intro pin
  cases pin with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok optional =>
    cases optional with
    | none => exact isQueryBoundP_pure _ _ _
    | some pin =>
      apply quiet_then
      intro checked
      cases checked with
      | fail error => exact isQueryBoundP_pure _ _ _
      | div => exact isQueryBoundP_pure _ _ _
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated =>
          unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
          apply quiet_then
          intro before
          split
          · exact isQueryBoundP_pure _ _ _
          · apply quiet_then
            intro admitted
            cases admitted
            · exact isQueryBoundP_pure _ _ _
            · exact begin_presence _
        all_goals exact isQueryBoundP_pure _ _ _

private theorem lift_quiet {β : Type} (work : ProbComp β) :
    (OracleComp.liftComp work EntrySpec).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 :=
  IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (isQueryBoundP_false _ 0)

section Bound
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}

private theorem side_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P) :
    ((side setup codec route verify reserveRegistration request).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 := by
  cases request
  case view | tick | pin =>
    simp only [side, StateT.run]
    exact isQueryBoundP_pure _ _ _
  case authenticate | reserve =>
    simp only [side, StateT.run]
    rw [isQueryBoundP_map_iff]
    exact lift_quiet _

private theorem handler_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : State n mlSource KemSK P) :
    ((acceptHandler source hmac old setup codec route verify reserveRegistration query).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output))
      (if Presence query then 1 else 0) := by
  rcases query with ((selected | oldQuery) | ready) | request
  · exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_bound source hmac selected before
  · change ((fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp ((old oldQuery).run (enter tailLens before)) EntrySpec).IsQueryBoundP _ 0
    rw [isQueryBoundP_map_iff]
    exact lift_quiet _
  · exact lift_quiet _
  · simp only [acceptHandler]
    exact side_quiet setup codec route verify reserveRegistration request before

/-- One executable entry Accept issues at most one entry value request: its single agreement driver reaches at most one presence leaf, and every other Accept effect is a lifted ProbComp computation without value requests. -/
theorem accept_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket)
    (before : State n mlSource KemSK P) :
    ((accept source hmac old setup codec route verify reserveRegistration packet).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 1 :=
  (typedAccept_presence packet).simulateQ_run_StateT_of_step
    (fun query current => handler_step source hmac old setup codec route verify reserveRegistration query current) before

end Bound


/-! ### Source-value dependency guards -/

#guard_full_output_values accept excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativeServerPinRecompute.program, RegistrationNativeServerPinRecompute.native]
#guard_full_output_values accept includes [RegistrationWorldAuthentication.program, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained]
#guard_full_output_values acceptHandler excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values agreementOld excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values agreementOld includes [RegistrationNativeSecretWordKemEarly.early,
  RegistrationNativeKemBackend.serverOther, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
#guard_full_output_values accept_real includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_real,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_coupled]
#guard_full_output_values accept_wellFormed includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.typedAccept]
#guard_full_output_values accept_bound includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_bound,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.sideTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.memoAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.memoAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreement_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreement_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.current_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.current_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_cold
