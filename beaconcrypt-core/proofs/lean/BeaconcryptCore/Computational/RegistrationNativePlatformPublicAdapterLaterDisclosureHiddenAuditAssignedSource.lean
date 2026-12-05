-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedFinish

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The original fixed-table callbacks restore their known source under seed materialization. The actual internally maintained graph supplies kernel-site premises; arbitrary adaptive source work retains its actual notes and states. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_forward_run {I S : Type} {spec : OracleSpec I} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (query : spec.Domain) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun query => entryPointLift (impl query)) query).run (before, allocator) =
      (fun result => (result.1, (result.2, allocator))) <$> (impl query).run before := by
  have actual := congrArg (fun distribution =>
    (fun result : (spec.Range query × S) × RegistrationNativeG3FirstTouch.Alloc n => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_point_fixed_env outputs ((impl query).run before) allocator)
  simpa only [entryFixedHandler, entryPointLift, StateT.run, Functor.map_map] using actual

private theorem fixed_map_run {S A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (f : A → B)
    (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun (_ : Unit) => f <$> work) ()).run (before, allocator) =
      Prod.map f id <$> (entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator) := by
  simp only [entryFixedHandler, StateT.run, state_map_apply, simulateQ_map, Functor.map_map, Prod.map_def, id_eq]

private theorem fixed_map_seed {S A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : StateT S (OracleComp (EntryPointSpec n)) A) (f : A → B)
    (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => left) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => right) ()).run (before, allocator)) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => f <$> left) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => f <$> right) ()).run (before, allocator) := by
  rw [fixed_map_run, fixed_map_run, simulateQ_map, source]

private theorem fixed_lift_seed {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (seedEffects seeds) (left.run before) = right.run before) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => entryPointLift left) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => entryPointLift right) ()).run (before, allocator) := by
  rw [fixed_forward_run, fixed_forward_run, simulateQ_map, source]

private theorem auth_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    simulateQ (seedEffects seeds) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv crypto verify pin packet) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv crypto verify pin packet := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv
  rw [← QueryImpl.simulateQ_compose]
  have neutral : seedEffects seeds ∘ₛ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks crypto verify =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks crypto verify := by
    funext query
    cases query <;>
      simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks,
        simulateQ_bind, simulateQ_spec_query, seedEffects, simulateQ_pure]
  rw [neutral]

private theorem side_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request) (before : State n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query).run before := by
  cases query with
  | view => rfl
  | tick => rfl
  | pin => rfl
  | authenticate pin packet =>
    change simulateQ (seedEffects seeds) ((fun result => (result, before)) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv crypto verify pin packet) = _
    rw [simulateQ_map, auth_seed]
    rfl
  | reserve =>
    change simulateQ (seedEffects seeds) ((fun result => (result.1, {before with platform := result.2})) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reserve.run before.platform)) = _
    rw [simulateQ_map, coins_seed_neutral]
    rfl

private theorem fixed_tap_projection {S L A : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → A → L → L)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    Prod.map id (fun state : (S × L) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => tap work note) ()).run ((before, log), allocator) =
      (entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator) := by
  simp only [entryFixedHandler, tap, StateT.run, simulateQ_map, state_map_apply, Functor.map_map,
    Prod.map_def, id_eq]

private theorem fixed_tapped_program_erase {I S L A : Type} {spec : OracleSpec I}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (work : OracleComp spec A) (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    Prod.map id (fun state : (S × L) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (simulateQ (entryFixedHandler outputs (fun query => tap (impl query) (note query))) work).run ((before, log), allocator) =
      (simulateQ (entryFixedHandler outputs impl) work).run (before, allocator) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query current
  rcases current with ⟨⟨entered, priorLog⟩, alloc⟩
  exact fixed_tap_projection outputs (impl query) (note query) entered priorLog alloc

section Accept
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
local notation "pointAccept" => entryPointAcceptHandler source hmac old crypto verify reserve

private theorem accept_seed_step
    (neutral : ∀ query before, simulateQ (seedEffects seeds) ((old query).run before) = (old query).run before)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs pointAccept query).run (before, allocator)) =
      (entryFixedHandler outputs pointAccept query).run (before, allocator) := by
  rcases query with (query | ready) | side
  · have driver := fixed_driver_seed outputs seeds source hmac old neutral
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.query query) before allocator
    simp only [simulateQ_spec_query] at driver
    change simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (entryPointDriver source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) query).run (before, allocator)) = _
    exact driver
  · change simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old crypto verify reserve query))
        (.inl (.inr ready))).run (before, allocator)) =
      (entryFixedHandler outputs (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old crypto verify reserve query))
        (.inl (.inr ready))).run (before, allocator)
    simp only [fixed_forward_run]
    change simulateQ (seedEffects seeds) ((fun result => (result.1, (result.2, allocator))) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) = _
    rw [simulateQ_map, coins_seed_neutral]
    rfl
  · change simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query)) side).run
          (before, allocator)) =
      (entryFixedHandler outputs (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query)) side).run
          (before, allocator)
    simp only [fixed_forward_run]
    rw [simulateQ_map, side_seed]

/-- The complete original fixed Accept is seed-neutral. Its actual authentication, reservation, retention and old agreement callbacks retain every result and state. -/
theorem fixed_accept_seed
    (neutral : ∀ query before, simulateQ (seedEffects seeds) ((old query).run before) = (old query).run before)
    (packet : registration.InitPacket) (before : State n mlSource KemSK P)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) =>
      entryPointAccept source hmac old crypto verify reserve packet) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => entryPointAccept source hmac old crypto verify reserve packet) ()).run
        (before, allocator) := by
  have nested := entry_fixed_nested outputs pointAccept
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before allocator
  change (simulateQ (entryFixedHandler outputs pointAccept)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, allocator) =
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointAccept source hmac old crypto verify reserve packet) ()).run
      (before, allocator) at nested
  rw [← nested]
  exact simulateQ_StateT_compose (entryFixedHandler outputs pointAccept) (seedEffects seeds) (entryFixedHandler outputs pointAccept)
    (fun query current => accept_seed_step outputs seeds source hmac old crypto verify reserve neutral query current.1 current.2)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) (before, allocator)

end Accept
section Finish
variable {I : Type} {base : OracleSpec I}
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "old" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
  (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge exposed
include table

omit seeds table in
private theorem actual_finish_erase (hidden : Bool)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    Prod.map id (fun state : (State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n =>
      (state.1.1, state.2)) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => ghostPointFinish (slotOf hidden) setup.hmac old setup wire index packet) ()).run
          ((before, log), allocator) =
      (entryFixedHandler outputs (fun (_ : Unit) => entryPointFinish (slotOf hidden) setup.hmac old setup wire index packet) ()).run
        (before, allocator) := by
  have actual := fixed_tapped_program_erase outputs (entryPointFinishHandler (slotOf hidden) setup.hmac old setup wire index packet)
    (fun query before _ log => finishNote index before query log)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client before log allocator
  rw [entry_fixed_nested, entry_fixed_nested] at actual
  exact actual

/-- Forward erasure of the actual decorated Finish gives the original undecorated fixed controller source law; the original known and hidden logs are never reconstructed or chosen. -/
theorem fixed_actual_finish_seed
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) :
    simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (fun (_ : Unit) => entryPointFinish (slotOf true) setup.hmac old setup wire index packet) ()).run
        (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => entryPointFinish (slotOf false) setup.hmac old setup wire index packet) ()).run
        (before, allocator) := by
  have actual := ghost_actual_finish_seed outputs seeds table setup wire selected pairs publicKey challenge exposed index packet
    before [] allocator prior
  rw [entry_fixed_nested, entry_fixed_nested] at actual
  change simulateQ (seedEffects seeds)
    ((entryFixedHandler outputs (fun (_ : Unit) => ghostPointFinish (slotOf true) setup.hmac old setup wire index packet) ()).run
      ((before, []), allocator)) =
    (entryFixedHandler outputs (fun (_ : Unit) => ghostPointFinish (slotOf false) setup.hmac old setup wire index packet) ()).run
      ((before, []), allocator) at actual
  have projected := congrArg (fun distribution => Prod.map id
    (fun state : (State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$> distribution) actual
  rw [← simulateQ_map, actual_finish_erase, actual_finish_erase] at projected
  exact projected

end Finish
private theorem fixed_tap_run {S L A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → A → L → L)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun (_ : Unit) => tap work note) ()).run ((before, log), allocator) =
      (fun result => (result.1, ((result.2.1, note before result.1 log), result.2.2))) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator) := by
  simp only [entryFixedHandler, tap, StateT.run, simulateQ_map, state_map_apply, Functor.map_map, Prod.map_def, id_eq]

private theorem fixed_tap_seed {S L A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → A → L → L)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => left) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => right) ()).run (before, allocator)) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => tap left note) ()).run ((before, log), allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => tap right note) ()).run ((before, log), allocator) := by
  rw [fixed_tap_run, fixed_tap_run, simulateQ_map, source]

/-- The locally supplied source step equations lift through an adaptive program when its original supported execution preserves the explicit invariant. Actual callbacks discharge these hypotheses internally. -/
theorem source_program_seed {I S A : Type} {spec : OracleSpec I}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (Inv : S → Prop)
    (keeps : ∀ query before, Inv before → ∀ result ∈ support ((left query).run before), Inv result.2)
    (step : ∀ query before, Inv before → simulateQ (seedEffects seeds) ((left query).run before) = (right query).run before)
    (work : OracleComp spec A) (before : S) (prior : Inv before) :
    simulateQ (seedEffects seeds) ((simulateQ left work).run before) = (simulateQ right work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure reply => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [step query before prior]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨reply, current⟩ supported
    have original : (reply, current) ∈ support ((left query).run before) := by
      apply count_support_simulate (seedEffects seeds)
      rw [step query before prior]
      exact supported
    exact ih reply current (keeps query before prior (reply, current) original)

section Family
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
open BeaconcryptCore.Refinement
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (exposed : Bool)

local notation "pointH" => entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
  allocation reserveRegistration reservePeer erased helper (slotOf true) exposed
local notation "pointK" => entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
  allocation reserveRegistration reservePeer erased helper (slotOf false) exposed
include table

/-- Every original raw callback has its known fixed source after materialization. The actual memo graph and live store supply the Server/Beacon kernel-site facts internally, while every parser/refusal/overflow remains. -/
theorem entry_family_source_seed (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (fun (_ : Unit) => pointH query) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => pointK query) ()).run (before, allocator) := by
  rcases query with (coin | command) | overflow
  · apply fixed_lift_seed
    exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds
      (.inl (.inl coin)) trivial before
  · cases command
    case accept raw =>
      unfold entryPointFamily
      dsimp only
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => rfl
      | some packet =>
        apply fixed_map_seed
        exact fixed_accept_seed outputs seeds setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
            selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration
          (agreement_server_seed setup selected pairs publicKey challenge exposed seeds checks representation created.seed)
          packet before allocator
    case finish owner raw =>
      change simulateQ (seedEffects seeds)
        ((entryFixedHandler outputs (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          entryPointFinish (slotOf true) setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
            setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))) ()).run
          (before, allocator)) =
        (entryFixedHandler outputs (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          entryPointFinish (slotOf false) setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
            setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))) ()).run
          (before, allocator)
      apply fixed_map_seed
      exact fixed_actual_finish_seed outputs seeds table setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        selected pairs publicKey challenge exposed owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) before allocator prior
    case build session payload =>
      apply fixed_lift_seed
      let observe := fun result : RustM (Option (U64 × alloc.vec.Vec U8)) =>
        RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family, StateT.run_map, simulateQ_map]
      exact congrArg (fun distribution => Prod.map observe id <$> distribution)
        (world_build_assigned_seed setup credential view failure allocation erased reservePeer helper writer setup.hmac seeds session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) before prior.2 live)
    all_goals
      apply fixed_lift_seed
      exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds _ (by trivial) before
  · cases overflow <;> apply fixed_lift_seed
    all_goals exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds _ (by trivial) before

private theorem tapped_raw_seed (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (note : State n mlSource KemSK P → RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → Log n → Log n)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before) :
    simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (fun (_ : Unit) => tap (pointH query) note) ()).run ((before, log), allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => tap (pointK query) note) ()).run ((before, log), allocator) :=
  fixed_tap_seed outputs seeds (pointH query) (pointK query) note before log allocator
    (entry_family_source_seed outputs seeds table setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper exposed query before allocator prior live)

/-- The actual decorated indexed template has the exact known fixed source after materialization, with the original Build and early Finish notes retained at their actual cuts. -/
theorem ghost_template_source_seed (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before) :
    simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper (slotOf true) selectedAccept) query).run
          ((before, log), allocator)) =
      (entryFixedHandler outputs (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept) query).run
          ((before, log), allocator) := by
  let rawSeed := tapped_raw_seed outputs seeds table setup checks representation created selected pairs publicKey challenge writer
    credential view failure allocation reserveRegistration reservePeer erased helper
  let isExposed := fun ordinal query => RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed
    (n := n) (source := mlSource) selectedAccept (.inl (ordinal, query))
  rcases query with ⟨ordinal, (coin | command) | overflow⟩ | extra
  · exact rawSeed (isExposed ordinal (.inl (.inl coin))) (.inl (.inl coin)) (fun _ _ log => log) before log allocator prior live
  · cases command
    case build session payload =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.build session payload)))) (.inl (.inr (.build session payload)))
        (buildNote session) before log allocator prior live
    case finish owner raw =>
      let actualOld := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
        (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge
        (isExposed ordinal (.inl (.inr (.finish owner raw))))
      let actualWire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
      let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
      change simulateQ (seedEffects seeds)
        ((entryFixedHandler outputs (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          ghostPointFinish (slotOf true) setup.hmac actualOld setup actualWire owner packet) ()).run ((before, log), allocator)) =
        (entryFixedHandler outputs (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          ghostPointFinish (slotOf false) setup.hmac actualOld setup actualWire owner packet) ()).run ((before, log), allocator)
      apply fixed_map_seed
      have actual := ghost_actual_finish_seed outputs seeds table setup actualWire selected pairs publicKey challenge
        (isExposed ordinal (.inl (.inr (.finish owner raw)))) owner packet before log allocator prior
      rw [entry_fixed_nested, entry_fixed_nested] at actual
      exact actual
    case create edPin mlPin kid =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.create edPin mlPin kid)))) (.inl (.inr (.create edPin mlPin kid))) (fun _ _ log => log) before log allocator prior live
    case bundle owner =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.bundle owner)))) (.inl (.inr (.bundle owner))) (fun _ _ log => log) before log allocator prior live
    case accept raw =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.accept raw)))) (.inl (.inr (.accept raw))) (fun _ _ log => log) before log allocator prior live
    case hmac key message =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.hmac key message)))) (.inl (.inr (.hmac key message))) (fun _ _ log => log) before log allocator prior live
    case hash bytes =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.hash bytes)))) (.inl (.inr (.hash bytes))) (fun _ _ log => log) before log allocator prior live
    case serverSend kid plaintext =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.serverSend kid plaintext)))) (.inl (.inr (.serverSend kid plaintext))) (fun _ _ log => log) before log allocator prior live
    case serverRaw raw =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.serverRaw raw)))) (.inl (.inr (.serverRaw raw))) (fun _ _ log => log) before log allocator prior live
    case beaconSend owner plaintext =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.beaconSend owner plaintext)))) (.inl (.inr (.beaconSend owner plaintext))) (fun _ _ log => log) before log allocator prior live
    case beaconRaw owner raw =>
      exact rawSeed (isExposed ordinal (.inl (.inr (.beaconRaw owner raw)))) (.inl (.inr (.beaconRaw owner raw))) (fun _ _ log => log) before log allocator prior live
  · exact rawSeed (isExposed ordinal (.inr overflow)) (.inr overflow) (fun _ _ log => log) before log allocator prior live
  · rcases extra with initial | post
    · cases initial
      rfl
    · let work : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n))
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Range post) :=
        entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post
          setup checks representation created selected pairs publicKey challenge writer post)
      have source : simulateQ (seedEffects seeds)
          ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator)) =
          (entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator) := by
        apply fixed_lift_seed
        rcases post with coin | request
        · exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds
            (.inl (.inl coin)) trivial before
        · cases request with
          | hmac key message =>
            exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds
              (.inl (.inr (.hmac key message))) trivial before
          | hash bytes =>
            exact quiet_source_seed setup checks representation created selected pairs publicKey challenge writer seeds
              (.inl (.inr (.hash bytes))) trivial before
      exact fixed_tap_seed outputs seeds work work (fun _ _ log => log) before log allocator source

/-- Every adaptive program over the original decorated indexed template has the known fixed source under the internally preserved assigned-graph/live-store invariant. -/
theorem ghost_template_program_source_seed {A : Type} (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) A)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before) :
    simulateQ (seedEffects seeds)
      ((simulateQ (entryFixedHandler outputs (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper (slotOf true) selectedAccept)) work).run
          ((before, log), allocator)) =
      (simulateQ (entryFixedHandler outputs (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept)) work).run
          ((before, log), allocator) :=
  source_program_seed seeds _ _ (fun state => AssignedMemo seeds state.1.1 state.2 ∧ FlightRefs state.1.1)
    (fun query current held result called => ghost_template_assigned outputs seeds table setup checks representation created selected
      pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf true)
      selectedAccept query current.1.1 current.1.2 current.2 held.1 held.2 result called)
    (fun query current held => ghost_template_source_seed outputs seeds table setup checks representation created selected
      pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
      selectedAccept query current.1.1 current.1.2 current.2 held.1 held.2)
    work ((before, log), allocator) ⟨prior, live⟩

end Family
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_accept_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_accept_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_accept_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_driver_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_actual_finish_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_actual_finish_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_actual_finish_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_actual_finish_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_program_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_program_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_program_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_assigned_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_actual_finish_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_program_seed]
