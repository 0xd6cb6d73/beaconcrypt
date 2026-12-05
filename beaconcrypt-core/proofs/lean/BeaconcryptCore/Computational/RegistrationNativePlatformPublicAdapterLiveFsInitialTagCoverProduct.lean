-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomProduct
/-! The actual initial client lifts through the same inner root interpreter and producer state projection, retaining its complete captured dispatch and private Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf wordT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (wordTG word_transport)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open PqxdhCorrelatedExtractFamily (Message)
/-- The generic Word projection retains the complete reply and private tag table. -/
theorem word_projectionI {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
    {σ σ' : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (S : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ m))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (S' : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ' m))
    (π : σ' → σ)
    (law : ∀ query state, Prod.map id π <$> (S' query).run state = (S query).run (π state))
    (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) (query : (VSpec RootT ObsT source KemSK).Domain)
    (privateState : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map π id) <$> (wordTG (P := P) S' trace' created credential policy query).run privateState =
      (wordTG (P := P) S trace created credential policy query).run (Prod.map π id privateState) :=
  word_transport S trace created credential policy S' π law trace' same query privateState
/-- The same initial client retains every captured dispatch and transports only the inner private coordinate. -/
theorem initial_program_transport {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
    {σ σ' : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (S : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ m))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (S' : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ' m))
    (π : σ' → σ)
    (law : ∀ query state, Prod.map id π <$> (S' query).run state = (S query).run (π state))
    (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (before : StateGI RootT source KemSK) (privateState : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map id (Prod.map π id)) <$>
      (simulateQ (stack (initialG lastOf refused bit) (wordTG (P := P) S' trace' created credential policy)) work).run (before, privateState) =
      (simulateQ (stack (initialG lastOf refused bit) (wordTG (P := P) S trace created credential policy)) work).run (before, Prod.map π id privateState) := by
  have transport := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (wordTG (P := P) S' trace' created credential policy)
    (wordTG (P := P) S trace created credential policy) (Prod.map π id)
    (word_projectionI S trace created credential policy S' π law trace' same)
    ((simulateQ (initialG lastOf refused bit) work).run before) privateState
  rw [stack_run, stack_run] at transport
  have flat := congrArg (Functor.map (fun point : (Value × StateGI RootT source KemSK) × (σ × (Nat → Option Message)) =>
    (point.1.1, (point.1.2, point.2)))) transport
  have eta : (fun point : Value × (StateGI RootT source KemSK × (σ × (Nat → Option Message))) =>
      (point.1, (point.2.1, point.2.2))) = id := by
    funext point
    rcases point with ⟨value, client, hidden⟩
    rfl
  have mapping : Prod.map id (Prod.map id (Prod.map π id)) =
      (fun point : Value × (StateGI RootT source KemSK × (σ' × (Nat → Option Message))) =>
        (point.1, (point.2.1, (π point.2.2.1, point.2.2.2)))) := by
    funext point
    rcases point with ⟨value, client, hidden, tags⟩
    rfl
  rw [mapping]
  simpa only [Functor.map_map, Prod.map, id_eq, eta, id_map] using flat
/-- Interpreting the original inner source preserves the full initial client and the actual backend poststate. -/
theorem initial_client_lift {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
    {σ C ι : Type} {innerSpec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (S : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ (OracleComp innerSpec)))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (handler : QueryImpl innerSpec (StateT C m))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (client : StateGI RootT source KemSK) (privateState : σ) (tags : Nat → Option Message) (backend : C) :
    (simulateQ handler ((simulateQ (stack (initialG lastOf refused bit)
      (wordTG (P := P) S trace created credential policy)) work).run (client, (privateState, tags)))).run backend =
      (fun point : Value × (StateGI RootT source KemSK × ((σ × C) × (Nat → Option Message))) =>
        ((point.1, (point.2.1, (point.2.2.1.1, point.2.2.2))), point.2.2.1.2)) <$>
      (simulateQ (stack (initialG lastOf refused bit)
        (wordTG (P := P) (stack S handler) (fun point : σ × C => trace point.1) created credential policy)) work).run
        (client, ((privateState, backend), tags)) :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_lift S trace handler created credential policy
    (initialG lastOf refused bit) work client privateState tags backend
#guard_full_output_values word_projectionI includes [word_transport]
#guard_full_output_values initial_program_transport includes [word_projectionI, OracleComp.map_run_simulateQ_eq_of_query_map_eq, stack_run]
#guard_full_output_values initial_client_lift includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_lift]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_projectionI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_projectionI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_client_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_client_lift
