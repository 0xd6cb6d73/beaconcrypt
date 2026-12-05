-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld
/-! The root-reference Beacon agreement driver of the Finish stage under the private memo handler and under the Codex interpreter.

On the memo side the driver presence leaf answers from the private root memo with the uniform root leaf, and every other agreement query runs the concrete tail Beacon agreement interpreter `EntryCallbacksFinish.agreementTail` (request log, then the Beacon Word primitive routing through `EntryCallbacksFinish.kernelBeacon`). On the Codex side every driver query runs the logged Word Beacon agreement `ArchivalWordBeaconFreeAgreement.agreement` (through `ArchivalRootReferenceBeaconClient.logged`) in the changed-root model over the concrete ambient. `ArchivalRootReferenceDriverMemoSource.program_ast_source` reduces the memo side, and `QueryImpl.simulateQ_mapStateTBase_run` the Codex side, to the same root-tracked agreement program over the agreement specification.

`prim_step` and `prim_program` couple the tail Beacon kernel with the Codex Beacon primitive on every program that issues only classical owner-local and KEM pool queries (`Issued`): classical primitives draw their coins from the World on both sides (`coins_body`, from `EntryCallbacksRealFinishWorld.world_step`), and pool queries go to the same early KEM provider. The root primitive of `kernelBeacon` (`pure .None`) is never reached, because root requests are answered by the uniform root leaf of `ArchivalRootReferenceDriverMemoSource.original` itself. `old_step` couples one agreement query of the two interpreters (root requests through the same uniform root leaf, with the Codex recording its write-only root history), `old_program` whole agreement programs, and `drive_step` whole allowed driver programs under the flattened Codex interpreter `flatOf`. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase Commutes)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf (CodexState)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld (Owners Env BodyState MemoState nativeAt codexAt
  bodyAt)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (function : A → B) (work : StateT S m A)
    (before : S) : (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  change work >>= (fun value => pure (value, before)) = _
  rw [bind_pure_comp]

/-- The Beacon primitive queries that the Beacon agreement issues outside its root requests: classical owner-local primitives and KEM pool queries. -/
def Issued {KemSK : Type} : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.inl _)) => True
  | _ => False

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
local notation "KERNEL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon (n := n)
  (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge exposed
local notation "PRIMITIVE" => RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n)
  (source := mlSource) (E := E) (KemSK := KemSK) setup

/-- Changed-root model programs commute with erasing the Word root history, for any reshaping of the history-erased result. -/
theorem service_erase {Value Other : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.Spec (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK)) Value)
    (shape : Value × CodexState n mlSource KemSK P → Other) (before : CodexState n mlSource KemSK P) :
    (fun result => shape (result.1, erase result.2)) <$> (simulateQ SERVICE work).run (erase before) =
      (fun result => shape (result.1, erase result.2)) <$> (simulateQ SERVICE work).run before := by
  have commuted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.program_commutes (n := n)
    (source := mlSource) (E := E) (P := P) setup
    (RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed
    work before
  have mapped := congrArg (fun run => shape <$> run) commuted
  simp only [Functor.map_map, Prod.map, id_eq] at mapped
  exact mapped.symm

local notation "WORLDTAIL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail (n := n)
  (mlSource := mlSource) (KemSK := KemSK) (P := P)

/-- Whole coin programs of the tail are the same programs on the Codex coin leaf, with the owner roster and the erased journal of the tail kept. -/
theorem coins_body {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (work : ProbComp Value) (tail : Tail n mlSource KemSK P) :
    Prod.map id (bodyAt start cache) <$> (simulateQ (fun coin => WORLDTAIL (.inl coin)) work).run tail =
      (fun result => (result.1, (tail.beacons, (RegistrationWorldAgreementCompiler.erase tail.world, erase result.2)))) <$>
        (simulateQ SERVICE (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins (n := n)
          (source := mlSource) (E := E) (KemSK := KemSK)) work)).run (codexAt start cache tail) := by
  induction work using OracleComp.inductionOn generalizing tail with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | query_bind coin next ih =>
    have step : Prod.map id (codexAt start cache) <$> (WORLDTAIL (.inl coin)).run tail =
        (simulateQ SERVICE (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins (n := n) (source := mlSource)
          (E := E) (KemSK := KemSK) coin)).run (codexAt start cache tail) :=
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.world_step setup checks
        representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
        reserveRegistration reservePeer erased helper candidate exposed start cache (.inl coin) tail
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ih]
    rw [← step, bind_map_left]
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail, StateT.run, bind_map_left]
    rfl

/-- One issued Beacon primitive query of the tail kernel is the same query of the Codex Beacon primitive, at the rendered state. -/
theorem prim_step (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) (issued : Issued query)
    (tail : Tail n mlSource KemSK P) :
    Prod.map id (bodyAt start cache) <$> (KERNEL owner oneTime query).run tail =
      (fun result => (result.1, (tail.beacons, (RegistrationWorldAgreementCompiler.erase tail.world, erase result.2)))) <$>
        (simulateQ SERVICE (PRIMITIVE owner oneTime query)).run (codexAt start cache tail) := by
  rcases query with (other | (pool | key)) | request
  · exact coins_body setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache _ tail
  · cases exposed
    all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, Functor.map_map, erase]
    all_goals rfl
  · exact issued.elim
  · exact issued.elim

local notation "TAIL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail (n := n)
  (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge exposed

/-- Whole issued Beacon primitive programs of the tail kernel are the same programs of the Codex Beacon primitive, at the rendered state. -/
theorem prim_program {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value)
    (issued : work.AllQueriesSatisfy (Issued (KemSK := KemSK))) (tail : Tail n mlSource KemSK P) :
    Prod.map id (bodyAt start cache) <$> (simulateQ (KERNEL owner oneTime) work).run tail =
      (fun result => (result.1, (tail.beacons, (RegistrationWorldAgreementCompiler.erase tail.world, erase result.2)))) <$>
        (simulateQ SERVICE (simulateQ (PRIMITIVE owner oneTime) work)).run (codexAt start cache tail) := by
  induction work using OracleComp.inductionOn generalizing tail with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | query_bind query next ih =>
    obtain ⟨first, rest⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp issued
    have step := prim_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache owner oneTime
      query first tail
    have ih' := fun reply current => ih reply (rest reply) current
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ih']
    have regroup : ((KERNEL owner oneTime query).run tail >>= fun result =>
        (fun inner => (inner.1, (result.2.beacons, (RegistrationWorldAgreementCompiler.erase result.2.world, erase inner.2)))) <$>
          (simulateQ SERVICE (simulateQ (PRIMITIVE owner oneTime) (next result.1))).run (codexAt start cache result.2)) =
        (Prod.map id (bodyAt start cache) <$> (KERNEL owner oneTime query).run tail) >>= fun result =>
          (fun inner => (inner.1, (result.2.1, (result.2.2.1, erase inner.2)))) <$>
            (simulateQ SERVICE (simulateQ (PRIMITIVE owner oneTime) (next result.1))).run result.2.2.2 := by
      rw [bind_map_left]
      rfl
    rw [regroup, step, bind_map_left]
    refine bind_congr fun result => ?_
    exact service_erase setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed _
      (fun inner => (inner.1, (tail.beacons, (RegistrationWorldAgreementCompiler.erase tail.world, inner.2)))) result.2

/-- Erase the Word root history of a Codex body state. -/
def eraseBody (state : BodyState n mlSource KemSK P) : BodyState n mlSource KemSK P := (state.1, (state.2.1, erase state.2.2))

/-- The memo-side agreement state rendered as the Codex body state. -/
def renderOld (start : RegistrationNativeKemServerState.State n mlSource) (state : RootOracle.QueryCache × Tail n mlSource KemSK P) :
    BodyState n mlSource KemSK P :=
  bodyAt start state.1 state.2

/-- The Codex Beacon agreement interpreter: the logged Word Beacon agreement run by the Codex body runner. -/
noncomputable def agreementBody (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Old (StateT (BodyState n mlSource KemSK P) ProbComp) := fun query =>
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun setup checks representation created
    selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
    reservePeer erased helper candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged (n := n) (mlSource := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup owner oneTime query)

/-- The memo-side Beacon agreement interpreter: the uniform root leaf on the root cache, the tail agreement interpreter otherwise. -/
noncomputable def agreementMemo (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Old (StateT (RootOracle.QueryCache × Tail n mlSource KemSK P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original setup.hmac (TAIL owner oneTime)

local notation "BODY" => agreementBody setup checks representation created selected pairs publicKey challenge wire route reserveFrame
  writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
local notation "MEMOOLD" => agreementMemo setup selected pairs publicKey challenge exposed

/-- Run equation of the Codex agreement interpreter: the request log is extended, then the Word Beacon primitive program runs in the changed-root model. -/
theorem agreementBody_run (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : Old.Domain) (before : BodyState n mlSource KemSK P) :
    (BODY owner oneTime query).run before =
      (fun result => (result.1, (before.1,
        ({ before.2.1 with requests := before.2.1.requests ++ RegistrationWorldAgreement.recorded query.1 }, result.2)))) <$>
        (simulateQ SERVICE (simulateQ (PRIMITIVE owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run before.2.2 := by
  simp only [agreementBody, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement, StateT.run_lift, StateT.run_bind,
    StateT.run_modify, pure_bind, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map
    ]

/-- A non-root Beacon agreement query of the tail interpreter is the same query of the Codex agreement interpreter, at the rendered state. -/
theorem tail_step (start : RegistrationNativeKemServerState.State n mlSource) (cache : RootOracle.QueryCache)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : Old.Domain)
    (issued : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some owner.kemHandle)
      query).AllQueriesSatisfy (Issued (KemSK := KemSK)))
    (tail : Tail n mlSource KemSK P) :
    Prod.map id (bodyAt start cache) <$> (TAIL owner oneTime query).run tail =
      Prod.map id eraseBody <$> (BODY owner oneTime query).run (bodyAt start cache tail) := by
  have program := prim_program setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache owner oneTime _ issued
    { tail with world := { tail.world with requests := tail.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }
  rw [agreementBody_run, Functor.map_map]
  exact program

/-- One agreement query of the memo interpreter is one agreement query of the Codex interpreter, after rendering and erasing the Word root history: root requests are answered by the same uniform root leaf, every other query by the same Beacon primitive program. -/
theorem old_step (start : RegistrationNativeKemServerState.State n mlSource)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : Old.Domain)
    (before : RootOracle.QueryCache × Tail n mlSource KemSK P) :
    Prod.map id (renderOld start) <$> (MEMOOLD owner oneTime query).run before =
      Prod.map id eraseBody <$> (BODY owner oneTime query).run (renderOld start before) := by
  rcases before with ⟨cache, tail⟩
  rcases query with ⟨request, word⟩
  have nonroot := fun (query : Old.Domain) (issued : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon
      (KemSK := KemSK) (some owner.kemHandle) query).AllQueriesSatisfy (Issued (KemSK := KemSK))) =>
    tail_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper candidate exposed start cache owner oneTime query issued tail
  cases request
  case root request =>
    rw [agreementBody_run]
    simp only [agreementMemo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, RegistrationWorldAgreement.recorded, List.append_nil,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, Functor.map_map]
    rfl
  all_goals simp only [agreementMemo, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original,
    StateT.run, Functor.map_map]
  case convertPublic key => exact nonroot (.convertPublic key, word) (by
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, Issued])
  case convertSecret role => exact nonroot (.convertSecret role, word) (by
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, Issued])
  case generate role => exact nonroot (.generate role, word) (by
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, Issued])
  case dh request => exact nonroot (.dh request, word) (by
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, Issued])
  case encapsulate key => exact nonroot (.encapsulate key, word) (by
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon])
  case decapsulate ciphertext => exact nonroot (.decapsulate ciphertext, word) (by
    cases ciphertext <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, Issued, map_eq_bind_pure_comp])

local notation "WORDRUN" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed

/-- The Codex body runner commutes with erasing the Word root history. -/
theorem wordRun_commutes {Value : Type}
    (work : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) :
    Commutes eraseBody (WORDRUN work) := by
  intro before
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run, Functor.map_map,
    Functor.map_map]
  exact (service_erase setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed _
    (fun (result : ((Value × Owners mlSource) × Env) × CodexState n mlSource KemSK P) =>
      (result.1.1.1, (result.1.1.2, (result.1.2, result.2)))) before.2.2).symm

/-- Whole agreement programs of the memo interpreter are agreement programs of the Codex interpreter, after rendering and erasing the Word root history. -/
theorem old_program {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp Old Value)
    (before : RootOracle.QueryCache × Tail n mlSource KemSK P) :
    Prod.map id (renderOld start) <$> (simulateQ (MEMOOLD owner oneTime) work).run before =
      Prod.map id eraseBody <$> (simulateQ (BODY owner oneTime) work).run (renderOld start before) := by
  let normalized : QueryImpl Old (StateT (BodyState n mlSource KemSK P) ProbComp) := fun query state =>
    Prod.map id eraseBody <$> (BODY owner oneTime query).run state
  have left := OracleComp.map_run_simulateQ_eq_of_query_map_eq (MEMOOLD owner oneTime) normalized (renderOld start)
    (fun query state => old_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start owner oneTime query state)
    work before
  have right := OracleComp.map_run_simulateQ_eq_of_query_map_eq (BODY owner oneTime) normalized eraseBody
    (fun query state => wordRun_commutes setup checks representation created selected pairs publicKey challenge wire route
      reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed _ state)
    work (renderOld start before)
  rw [left, right]
  rfl

theorem wordRun_simulateQ {ι' Value : Type} {spec : OracleSpec ι'}
    (impl : QueryImpl spec (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State)))
    (work : OracleComp spec Value) (before : BodyState n mlSource KemSK P) :
    (WORDRUN (simulateQ impl work)).run before = (simulateQ (fun query => WORDRUN (impl query)) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    rw [simulateQ_pure, simulateQ_pure,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_pure, StateT.run_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_bind, StateT.run_bind]
    exact bind_congr fun result => ih result.1 result.2

/-- The flattened Codex Finish state: the root map and the Codex body state. -/
abbrev FlatState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) := Roots × BodyState n mlSource KemSK P

omit primitive in
/-- The flattened Codex state a memo-side Finish state stands for. -/
def render (start : RegistrationNativeKemServerState.State n mlSource) (memo : MemoState n mlSource KemSK P) :
    FlatState n mlSource KemSK P :=
  (memo.1.roots, bodyAt start memo.1.cache memo.2)

omit primitive in
/-- Erase the Word root history of a flattened Codex state. -/
def flatErase (state : FlatState n mlSource KemSK P) : FlatState n mlSource KemSK P := (state.1, eraseBody state.2)

/-- The flattened Codex interpreter of a root-tracking Word-level handler. -/
noncomputable def flatOf {ι' : Type} {spec : OracleSpec ι'}
    (impl : QueryImpl spec (StateT Roots (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource)
      (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State)))) :
    QueryImpl spec (StateT (FlatState n mlSource KemSK P) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$> (WORDRUN ((impl query).run before.1)).run before.2

theorem flatOf_program {ι' Value : Type} {spec : OracleSpec ι'}
    (impl : QueryImpl spec (StateT Roots (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := mlSource)
      (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State))))
    (work : OracleComp spec Value) (roots : Roots) (before : BodyState n mlSource KemSK P) :
    (simulateQ (flatOf setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper candidate exposed impl) work).run (roots, before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (WORDRUN ((simulateQ impl work).run roots)).run before := by
  induction work using OracleComp.inductionOn generalizing roots before with
  | pure value =>
    rw [simulateQ_pure, simulateQ_pure, StateT.run_pure, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind, StateT.run_bind,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_bind, map_bind]
    simp only [flatOf, StateT.run, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

local notation "LOGGED" => RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged (n := n)
  (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup

/-- A whole allowed root-reference driver program (in particular the bounded Beacon admission driver) under the private memo driver handler with the concrete tail Beacon agreement interpreter, and under the flattened Codex interpreter of the Word-level driver source: equal replies, and the rendered memo poststate is the history-erased Codex poststate. -/
theorem drive_step {Value : Type} (start : RegistrationNativeKemServerState.State n mlSource)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : MemoState n mlSource KemSK P) :
    Prod.map id (render start) <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
      (TAIL owner oneTime)) work).run before =
      Prod.map id flatErase <$> (simulateQ (flatOf setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
        ((LOGGED owner oneTime).mapStateTBase RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source)) work).run
        (render start before) := by
  have ast := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source setup.hmac
    (TAIL owner oneTime) work allowed before
  have old := old_program setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed start owner oneTime
    ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run before.1.roots)
    (before.1.cache, before.2)
  simp only [agreementMemo] at old
  have left : Prod.map id (render start) <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler
      setup.hmac (TAIL owner oneTime)) work).run before =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (Prod.map id (renderOld start) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original setup.hmac
          (TAIL owner oneTime)) ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run
            before.1.roots)).run (before.1.cache, before.2)) := by
    rw [← ast, Functor.map_map, Functor.map_map]
    rfl
  have right : Prod.map id flatErase <$> (simulateQ (flatOf setup checks representation created selected pairs publicKey challenge wire
      route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
      ((LOGGED owner oneTime).mapStateTBase RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source)) work).run
      (render start before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (Prod.map id eraseBody <$>
        (simulateQ (BODY owner oneTime) ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run
          before.1.roots)).run (renderOld start (before.1.cache, before.2))) := by
    rw [flatOf_program, ← QueryImpl.simulateQ_mapStateTBase_run, wordRun_simulateQ, Functor.map_map, Functor.map_map]
    rfl
  rw [left, right, old]

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.Issued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.Issued

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.service_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.service_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.coins_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.coins_body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.prim_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.prim_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.prim_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.prim_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.eraseBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.eraseBody

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.renderOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.renderOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementBody

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementMemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementBody_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.agreementBody_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.tail_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.tail_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.old_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.wordRun_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.wordRun_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.old_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.old_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.wordRun_simulateQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.wordRun_simulateQ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.FlatState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.FlatState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatErase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatOf_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatOf_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.drive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.drive_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver
