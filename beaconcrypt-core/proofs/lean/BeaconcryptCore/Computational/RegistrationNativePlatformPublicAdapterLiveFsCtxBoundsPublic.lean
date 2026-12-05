-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsClient

/-! The original public upper adapter retains one original native class. These class costs preserve the original mode-P reply projection and all state layers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {S Reader Response : Type}

/-- Public fourteen-class costs keep ordinary core costs and the one chosen secrecy send. -/
def publicCost (kind : QueryClass) (index : Fin 14) : Nat :=
  if core : index.val < 12 then coreCost kind ⟨index.val, core⟩
  else match kind with | .raw => 0 | _ => 1

private theorem ledger_cost_class (kind : QueryClass) (query : RegistrationNativeInterface.FullSpec.Domain) :
    ledgerCost kind query = publicCost kind (RegistrationNativeInterface.queryClass query) := by
  cases query with
  | inl core =>
    cases core with
    | inl coin => rfl
    | inr command => cases command <;> rfl
  | inr secrecy => cases secrecy <;> cases kind <;> rfl

private theorem observe_full_count (query : RegistrationNativeInterface.Query) (index : Fin 14) :
    (RegistrationNativeInterface.observeFull query).IsQueryBoundP
      (fun request => RegistrationNativeInterface.queryClass request = index)
      (if RegistrationNativeInterface.queryClass query = index then 1 else 0) := by
  by_cases active : RegistrationNativeInterface.queryClass query = index
  · cases query with
    | inl core => cases core <;> simp [RegistrationNativeInterface.observeFull, active]
    | inr secrecy => simp [RegistrationNativeInterface.observeFull, active]
  · cases query with
    | inl core => cases core <;> simp [RegistrationNativeInterface.observeFull, active]
    | inr secrecy => simp [RegistrationNativeInterface.observeFull, active]

/-- The actual mode-P adapter makes one native full query and applies only the original public reply projection. -/
theorem upper_count (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (index : Fin 14) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query).IsQueryBoundP
      (fun request => RegistrationNativeInterface.queryClass request = index)
      (if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = index then 1 else 0) := by
  change (simulateQ RegistrationNativeInterface.observeFull
    ((RegistrationNativeInterface.ModeSpec .P).query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))).IsQueryBoundP _ _
  erw [simulateQ_spec_query]
  exact observe_full_count _ _

/-- Local all-state native-full interpreter algebra composes the exact public upper query, retaining the complete reply and state. Concrete client costs supply step internally. -/
theorem upper_class (kind : QueryClass)
    (impl : QueryImpl RegistrationNativeInterface.FullSpec (StateT S (OracleComp ServiceSpec)))
    (stepBound : ∀ query before, ((impl query).run before).IsQueryBoundP
      (servicePredicate kind) (publicCost kind (RegistrationNativeInterface.queryClass query)))
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (before : S) :
    ((simulateQ impl (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query)).run before).IsQueryBoundP
      (servicePredicate kind)
      (publicCost kind (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  have result := FinitePartitionQueryBounds.weighted_bound RegistrationNativeInterface.queryClass (publicCost kind)
    (fun index => if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = index then 1 else 0)
    impl (servicePredicate kind) (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query)
    (upper_count query) stepBound before
  simpa using result

private theorem original_handler_run
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run ledger =
      simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
        ((simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query)).run ledger) := by
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
    (RegistrationNativeLedger.handler crypto codec serverKid bounds))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query)).run ledger) = _
  exact (QueryImpl.simulateQ_mapStateTBase_run RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    (RegistrationNativeLedger.handler crypto codec serverKid bounds)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query) ledger).symm

/-- Read continuations issue no low command, including absent/refused KEM handles and every actual returned reply. -/
theorem readG_count {Root ObsT : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK) (index : Fin 12) :
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG (ObsT := ObsT) refused request).run before).IsQueryBoundP
      (fun query => wordClass query = some index) 0 := by
  dsimp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG, StateT.run]
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (fun impossible => by cases impossible), fun actual => ?_⟩
  change (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request before actual).IsQueryBoundP
    (fun query => wordClass query = some index) 0
  cases actual with
  | policy => exact isQueryBoundP_pure _ _ _
  | stopped => exact isQueryBoundP_pure _ _ _
  | value reply => exact isQueryBoundP_pure _ _ _
  | kem handle =>
    cases handle with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK]
    | some handle =>
      by_cases refusedHandle : refused = some handle <;>
        simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, refusedHandle, wordClass]
      erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro impossible
      cases impossible

variable {budget : PqxdhDeploymentInterface.Budget} {n : Nat} {source : RegistrationNativeMldsa.Source}
variable {P KemSK I E : Type} {base : OracleSpec I}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

private noncomputable def actualLedger
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (RegistrationNativeLedger.handler crypto codec serverKid bounds)
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (fun query => simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query))
      (Component.wordQueries cfg rootIndex target))

private theorem actual_ledger_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((actualLedger cfg rootIndex target lastOf scope crypto codec serverKid bounds query).run
      (ledger, (before, word))).IsQueryBoundP (servicePredicate kind)
      (publicCost kind (RegistrationNativeInterface.queryClass query)) := by
  rw [actualLedger, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  apply (isQueryBoundP_map_iff _ _ _).mpr
  have result := lowered_native_ledger_class kind cfg rootIndex target lastOf scope crypto codec serverKid bounds
    query ledger before word
  rw [← QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at result
  rw [ledger_cost_class] at result
  exact (isQueryBoundP_map_iff _ _ _).mp result

/-- The original all-state public handler is realized by its literal native ledger, low callback and Word service. Every poststate and original mode-P projection is retained. -/
theorem original_handler_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run ledger)).run before)).run word).IsQueryBoundP
      (servicePredicate kind)
      (publicCost kind (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  have result := upper_class kind (actualLedger cfg rootIndex target lastOf scope crypto codec serverKid bounds)
    (fun request current => actual_ledger_class kind cfg rootIndex target lastOf scope crypto codec serverKid bounds
      request current.1 current.2.1 current.2.2) query (ledger, (before, word))
  rw [original_handler_run, ← QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  simp only [isQueryBoundP_map_iff]
  exact result

/-- The actual read decision and optional real provider call have zero CTX-class cost at every client and Word state. -/
theorem readG_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG refused request).run before)).run word).IsQueryBoundP
      (servicePredicate kind) 0 := by
  have result := word_program_class kind cfg rootIndex target
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG refused request).run before)
    (fun _ => 0) (readG_count refused request before) word
  simpa using result

/-- Pure private bookkeeping commits the actual returned original ledger after all real effects. -/
theorem ledgerLowG_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG lastOf crypto serverKid bounds query).run before)).run word).IsQueryBoundP
      (servicePredicate kind)
      (publicCost kind (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  let codec := RegistrationNativeWire.ledgerCodec
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
  change ((simulateQ (Component.wordQueries cfg rootIndex target) (do
    let result ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query before))
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before.ledger)).run before
    pure (result.1.1, { result.2 with ledger := result.1.2 }))).run word).IsQueryBoundP _ _
  rw [simulateQ_bind, StateT.run_bind]
  apply isQueryBoundP_bind (m := 0)
    (original_handler_class kind cfg rootIndex target lastOf
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query before)
      crypto codec serverKid bounds query before.ledger before word)
  intro actual _
  simp only [simulateQ_pure, StateT.run_pure]
  exact isQueryBoundP_pure _ _ _

/-- Reads are inactive; public commands retain the exact original fourteen-class bill. -/
def clientCost (kind : QueryClass) :
    RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕ RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Nat
  | .inl query => publicCost kind
      (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
  | .inr _ => 0

/-- Both branches of the original complete record client close their actual all-state resource allowance internally. -/
theorem ledgerG_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused query).run before)).run word).IsQueryBoundP
      (servicePredicate kind) (clientCost kind query) := by
  cases query with
  | inl query => exact ledgerLowG_class kind cfg rootIndex target lastOf crypto serverKid bounds query before word
  | inr request => exact readG_class kind cfg rootIndex target refused request before word

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.original_handler_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.original_handler_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerLowG_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerLowG_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerG_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerG_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coreCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_count includes [
  OracleComp.isQueryBoundP_query_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_class includes [
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.weighted_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_count]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.original_handler_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_native_ledger_class,
  QueryImpl.simulateQ_mapStateTBase_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_count includes [
  OracleComp.isQueryBoundP_query_bind_iff,
  OracleComp.isQueryBoundP_map_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_count]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerLowG_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.original_handler_class,
  OracleComp.isQueryBoundP_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerG_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerLowG_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.readG_class]
