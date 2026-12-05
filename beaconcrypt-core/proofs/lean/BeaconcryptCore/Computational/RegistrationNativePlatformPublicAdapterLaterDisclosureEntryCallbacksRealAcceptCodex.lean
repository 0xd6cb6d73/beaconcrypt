-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver
/-! The whole root-reference Current Accept under the memo handler and under the Codex interpreter.

`flat_commutes` and `program_commutes` show that the flattened Codex interpreter commutes with erasing the Word root history. `coupled_bind` composes a coupled prefix with coupled continuations on the memo-side support, using this commutation; `coupled_pure` is the pure case. Following the literal structure of `ArchivalRootReferenceCurrent.typedAccept` (parsed-attempt tick, stored pin, World authentication, two replay views, reservation, the bounded Server admission driver and retention), `begin_coupled`, `afterAuthentication_coupled`, `afterPin_coupled` and `accept_coupled` compose the leaf couplings of `RealAcceptLeaf` and the driver coupling of `RealAcceptDriver`, and `typedAccept_step` is the whole callback from the unmasked rendering of the memo start state. The only premises are the memo validity and the token-store reference coverage of the start state, which the driver coupling needs before retention. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Spec boundary)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase Commutes)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf (MemoState CodexState FlatState maskTail word codex
  codexMasked flatErase)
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
variable (candidate : MlKemSharedSecret) (exposed : Bool)

local notation "SERVICE" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service (n := n)
  (mlSource := mlSource) (P := P) setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed
local notation "FLAT" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat (n := n)
  (mlSource := mlSource) (P := P) setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed
local notation "MEMO" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo (n := n)
  (mlSource := mlSource) (P := P) setup checks representation created selected pairs publicKey challenge wire route reserveRegistration exposed
local notation "TAIL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail (n := n) (mlSource := mlSource)
  (P := P) setup checks representation created.seed selected pairs publicKey challenge exposed

/-- Every flattened Codex query commutes with erasing the Word root history. -/
theorem flat_commutes (query : Spec.Domain) : Commutes flatErase (FLAT query) := by
  intro before
  rcases before with ⟨roots, state⟩
  have word := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.program_commutes (n := n)
    (source := mlSource) (E := E) (P := P) setup
    (RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source (n := n) (mlSource := mlSource) (E := E)
      (KemSK := KemSK) checks query).run roots) state
  have mapped := congrArg (fun run => (fun result => (result.1.1, (result.1.2, result.2))) <$> run) word
  simp only [Functor.map_map, Prod.map, id_eq] at mapped
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat_run,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat_run]
  simp only [Functor.map_map, Prod.map, id_eq, flatErase]
  exact mapped

/-- Whole flattened Codex programs commute with erasing the Word root history. -/
theorem program_commutes {α : Type} (work : OracleComp Spec α) : Commutes flatErase (simulateQ FLAT work) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_simulateQ flatErase (fun _ => rfl) _
    (flat_commutes setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper candidate exposed) work

/-- The coupling of one memo-side and one Codex program from given start states. -/
def Coupled {α : Type} (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (work : OracleComp Spec α)
    (before : MemoState n mlSource KemSK P) (start : FlatState n mlSource KemSK P) : Prop :=
  Prod.map id codexMasked <$> (simulateQ (MEMO front) work).run before = Prod.map id flatErase <$> (simulateQ FLAT work).run start

theorem coupled_pure {α : Type} (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (value : α)
    (before : MemoState n mlSource KemSK P) :
    Coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front (pure value) before (codexMasked before) := by
  simp only [Coupled, simulateQ_pure, StateT.run_pure, map_pure]
  rfl

theorem coupled_bind {α β : Type} (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (work : OracleComp Spec α) (next : α → OracleComp Spec β) (before : MemoState n mlSource KemSK P) (start : FlatState n mlSource KemSK P)
    (first : Coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
      failure allocation reserveRegistration reservePeer erased helper candidate exposed front work before start)
    (rest : ∀ result ∈ support ((simulateQ (MEMO front) work).run before),
      Coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
        failure allocation reserveRegistration reservePeer erased helper candidate exposed front (next result.1) result.2
        (codexMasked result.2)) :
    Coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front (work >>= next) before start := by
  unfold Coupled at first rest ⊢
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [bind_congr_of_forall_mem_support _ rest]
  have regroup : ((simulateQ (MEMO front) work).run before >>= fun result =>
      Prod.map id flatErase <$> (simulateQ FLAT (next result.1)).run (codexMasked result.2)) =
      (Prod.map id codexMasked <$> (simulateQ (MEMO front) work).run before) >>= fun result =>
        Prod.map id flatErase <$> (simulateQ FLAT (next result.1)).run result.2 := by
    rw [bind_map_left]
    rfl
  rw [regroup, first, bind_map_left]
  exact bind_congr fun result => (program_commutes setup checks representation created selected pairs publicKey challenge wire route
    reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
    (next result.1) result.2).symm

local notation "COUPLED" => Coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
  credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed

omit primitive in
/-- Boundary queries of the memo handler keep the private memo and the token store. -/
theorem boundary_keeps (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (tail : Tail n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request × MemoState n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (MEMO front) (boundary request)).run (memo, (store, tail)))) :
    ∃ after : Tail n mlSource KemSK P, result.2 = (memo, (store, after)) := by
  cases request
  all_goals simp only [boundary, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler, StateT.run, support_map, support_pure,
    Set.mem_image, Set.mem_singleton_iff] at supported
  case view => exact ⟨tail, by rw [supported]⟩
  all_goals
    obtain ⟨actual, _called, same⟩ := supported
    exact ⟨actual.2, by rw [← same]⟩

omit primitive in
private theorem memo_retain (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) {α : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α) :
    simulateQ (MEMO front) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work)) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL)) work := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.handler]

/-- Replay check and the complete Server admission driver with retention. -/
theorem begin_coupled (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (authenticated : registration.AuthenticatedInit) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (tail : Tail n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac memo)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front) :
    COUPLED front (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) (memo, (front, tail))
      (codexMasked (memo, (front, tail))) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  apply coupled_bind
  · unfold Coupled
    simp only [boundary, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.view_step setup checks representation created
      selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer
      erased helper candidate exposed front _
  intro viewed seen
  simp only [boundary, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler, StateT.run, support_pure,
    Set.mem_singleton_iff] at seen
  subst seen
  split
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client
  rw [simulateQ_bind]
  apply coupled_bind
  · unfold Coupled
    rw [memo_retain]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.drive_step setup checks representation
      created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
      reservePeer erased helper candidate exposed _
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed 9 _ _) _ valid referenced
  intro driven _
  rcases driven with ⟨outcome, after⟩
  rcases outcome with outcome | error | _
  · rcases outcome with frame | ⟨word, completion⟩
    · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
        view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
    · rcases completion with aborted | ready | ready
      · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
          view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
      · unfold Coupled
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift]
        exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.retain_step setup checks representation
          created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
          reservePeer erased helper candidate exposed front _ ready
      · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
          view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _

/-- The second replay view, reservation and admission after successful authentication. -/
theorem afterAuthentication_coupled (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (authenticated : registration.AuthenticatedInit) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (tail : Tail n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac memo)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front) :
    COUPLED front (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)
      (memo, (front, tail)) (codexMasked (memo, (front, tail))) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  apply coupled_bind
  · unfold Coupled
    simp only [boundary, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.view_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _
  intro viewed seen
  simp only [boundary, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.memo,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler, StateT.run, support_pure,
    Set.mem_singleton_iff] at seen
  subst seen
  split
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  apply coupled_bind
  · unfold Coupled
    simp only [boundary, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.reserve_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _
  intro reserved supported
  obtain ⟨after, same⟩ := boundary_keeps setup checks representation created selected pairs publicKey challenge wire route
    reserveRegistration exposed front .reserve memo front tail reserved supported
  rcases reserved with ⟨admitted, state⟩
  simp only at same
  subst same
  cases admitted
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  · exact begin_coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front authenticated memo after valid referenced

/-- Authentication against the stored pin and everything after it. -/
theorem afterPin_coupled (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (tail : Tail n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac memo)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front) :
    COUPLED front (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)
      (memo, (front, tail)) (codexMasked (memo, (front, tail))) := by
  rcases pin with optional | error | _
  · rcases optional with _ | pin
    · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
    · unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin
      apply coupled_bind
      · unfold Coupled
        simp only [boundary, simulateQ_spec_query]
        exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.authenticate_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ pin packet
      intro checked supported
      obtain ⟨after, same⟩ := boundary_keeps setup checks representation created selected pairs publicKey challenge wire route
        reserveRegistration exposed front (.authenticate pin packet) memo front tail checked supported
      rcases checked with ⟨reply, state⟩
      simp only at same
      subst same
      rcases reply with ⟨events, authentication⟩ | error | _
      · cases authentication
        case Accepted authenticated => exact afterAuthentication_coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front authenticated memo after valid referenced
        all_goals exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
      · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
      · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _
  · exact coupled_pure setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ _

/-- The stored pin read and everything after it. -/
theorem accept_coupled (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (packet : registration.InitPacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (tail : Tail n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac memo)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front) :
    COUPLED front (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)
      (memo, (front, tail)) (codexMasked (memo, (front, tail))) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
  apply coupled_bind
  · unfold Coupled
    simp only [boundary, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.pin_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _ rfl
  intro pinned supported
  obtain ⟨after, same⟩ := boundary_keeps setup checks representation created selected pairs publicKey challenge wire route
    reserveRegistration exposed front .pin memo front tail pinned supported
  rcases pinned with ⟨reply, state⟩
  simp only at same
  subst same
  exact afterPin_coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front packet reply memo after valid referenced

/-- The whole root-reference Current Accept from the unmasked rendering of the memo start state: equal replies, and the masked rendering of the memo poststate is the history-erased Codex poststate. -/
theorem typedAccept_step (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (packet : registration.InitPacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (tail : Tail n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac memo)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front) :
    Prod.map id codexMasked <$> (simulateQ (MEMO front) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
      packet)).run (memo, (front, tail)) =
      Prod.map id flatErase <$> (simulateQ FLAT (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
        packet)).run (codex (memo, (front, tail))) := by
  change COUPLED front _ _ _
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  apply coupled_bind
  · unfold Coupled
    simp only [boundary, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.tick_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front _
  intro ticked supported
  obtain ⟨after, same⟩ := boundary_keeps setup checks representation created selected pairs publicKey challenge wire route
    reserveRegistration exposed front .tick memo front tail ticked supported
  rcases ticked with ⟨reply, state⟩
  simp only at same
  subst same
  exact accept_coupled setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed front packet memo after valid referenced

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.flat_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.flat_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.program_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.program_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.Coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.Coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.coupled_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.coupled_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.coupled_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.coupled_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.boundary_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.boundary_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.begin_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.begin_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.afterAuthentication_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.afterAuthentication_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.afterPin_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.afterPin_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.accept_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.accept_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.typedAccept_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.typedAccept_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex
