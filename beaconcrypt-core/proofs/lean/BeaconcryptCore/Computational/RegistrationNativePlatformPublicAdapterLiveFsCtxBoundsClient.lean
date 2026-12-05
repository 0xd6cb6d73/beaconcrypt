-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsLedger

/-! The original generic client asks for one view and one actual low request. Native byte lowering retains the original size refusals and never adds a second low request. These local source caps compose through the actual all-state Word service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {budget : PqxdhDeploymentInterface.Budget}
variable {Reader Response : Type}
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}

/-- The original low callback emits one active low class and an unrestricted zero-cost view. -/
theorem lowG_count {Root ObsT : Type}
    (lastOf : ObsT → Option Root) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.Low.Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK) (index : Fin 12) :
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope query).run before).IsQueryBoundP (fun request => wordClass request = some index)
      (if RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) = index then 1 else 0) := by
  by_cases active : RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) = index
  · simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG, StateT.run, wordClass, active]
  · simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG, StateT.run, wordClass, active]

private theorem low_query_count (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (original : RegistrationNativeInterface.Spec.Domain)
    (same : RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) =
      RegistrationNativeLedgerCaps.coreKind original) (index : Fin 12) :
    OracleComp.IsQueryBoundP (spec := RegistrationNativePlatformPublicAdapterLowSpec.Spec) (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query)
      (fun request => RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery request) = index)
      (if RegistrationNativeLedgerCaps.coreKind original = index then 1 else 0) := by
  rw [isQueryBoundP_query_iff]
  intro active
  rw [same] at active
  simp only [active, ite_true, Nat.zero_lt_one]

/-- Native lowering either emits the same original core class once or retains its literal pure refusal. Oversized secrecy sends keep the refused low constructor. -/
theorem native_lower_count (query : RegistrationNativeInterface.Spec.Domain) (index : Fin 12) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query).IsQueryBoundP
      (fun request => RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery request) = index)
      (if RegistrationNativeLedgerCaps.coreKind query = index then 1 else 0) := by
  cases query with
  | inl coin =>
    exact low_query_count _ (.inl coin) rfl index
  | inr command =>
    cases command with
    | create ed ml kid =>
      by_cases first : ed.length ≤ Usize.max
      · by_cases second : ml.length ≤ Usize.max
        ·
          dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
          erw [dite_eq_left first]
          erw [dite_eq_left second]
          exact low_query_count _ (.inr (.create ed ml kid)) rfl index
        ·
          dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
          erw [dite_eq_left first]
          erw [dite_eq_right second]
          exact isQueryBoundP_pure _ _ _
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right first]
        exact isQueryBoundP_pure _ _ _
    | build handle payload =>
      cases payload with
      | none =>
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        exact low_query_count _ (.inr (.build handle none)) rfl index
      | some bytes =>
        by_cases fits : bytes.length ≤ Usize.max
        ·
          dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
          erw [dite_eq_left fits]
          exact low_query_count _ (.inr (.build handle (some bytes))) rfl index
        ·
          dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
          erw [dite_eq_right fits]
          exact isQueryBoundP_pure _ _ _
    | bundle owner =>
      dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
      exact low_query_count _ (.inr (.bundle owner)) rfl index
    | hmac key message =>
      dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
      exact low_query_count _ (.inr (.hmac key message)) rfl index
    | hash message =>
      dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
      exact low_query_count _ (.inr (.hash message)) rfl index
    | accept bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.accept bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact isQueryBoundP_pure _ _ _
    | finish owner bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.finish owner bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact isQueryBoundP_pure _ _ _
    | serverRaw bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.serverRaw bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact isQueryBoundP_pure _ _ _
    | beaconRaw owner bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.beaconRaw owner bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact isQueryBoundP_pure _ _ _
    | serverSend owner bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.serverSend owner bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact low_query_count _ (.inr (.serverSend owner bytes)) rfl index
    | beaconSend owner bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_left fits]
        exact low_query_count _ (.inr (.beaconSend owner bytes)) rfl index
      ·
        dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        erw [dite_eq_right fits]
        exact low_query_count _ (.inr (.beaconSend owner bytes)) rfl index

/-- Exact native lowering and the generic low callback retain one active core class, all replies and the reached private state. -/
theorem lowered_lowG_count {Root ObsT : Type}
    (lastOf : ObsT → Option Root) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativeInterface.Spec.Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK) (index : Fin 12) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope) (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)).run before).IsQueryBoundP
      (fun request => wordClass request = some index)
      (if RegistrationNativeLedgerCaps.coreKind query = index then 1 else 0) := by
  simpa only [Nat.mul_one] using state_class_bound
    (fun request => RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery request) = index)
    (fun request => wordClass request = some index) (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope) (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)
    (if RegistrationNativeLedgerCaps.coreKind query = index then 1 else 0) 1
    (native_lower_count query index) (fun request current => lowG_count lastOf scope request current index) before

variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The concrete Word backend internally closes the complete native-lowered client allowance at every private and Word state. -/
theorem lowered_lowG_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativeInterface.Spec.Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope) (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)).run before)).run word).IsQueryBoundP
      (servicePredicate kind) (coreCost kind (RegistrationNativeLedgerCaps.coreKind query)) := by
  have result := word_program_class kind cfg rootIndex target
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope) (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)).run before)
    (fun index => if RegistrationNativeLedgerCaps.coreKind query = index then 1 else 0)
    (lowered_lowG_count lastOf scope query before) word
  simpa using result

private noncomputable def nativeClient
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope) :
    QueryImpl RegistrationNativeInterface.Spec
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK ×
        State n source P KemSK) (OracleComp ServiceSpec)) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (fun query => simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope)
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query))
    (Component.wordQueries cfg rootIndex target)

private theorem native_client_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativeInterface.Spec.Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((nativeClient cfg rootIndex target lastOf scope query).run (before, word)).IsQueryBoundP
      (servicePredicate kind) (coreCost kind (RegistrationNativeLedgerCaps.coreKind query)) := by
  rw [nativeClient, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  exact (isQueryBoundP_map_iff _ _ _).mpr
    (lowered_lowG_class kind cfg rootIndex target lastOf scope query before word)

/-- The original ledger's ONEsend allowance is realized through actual native lowering, the original generic client and the configured Word service, with every returned state retained. -/
theorem lowered_native_ledger_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope)
        (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
          ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run ledger))).run before)).run word).IsQueryBoundP
      (servicePredicate kind) (ledgerCost kind query) := by
  have closed := native_ledger_class kind (nativeClient cfg rootIndex target lastOf scope)
    (fun request current => native_client_class kind cfg rootIndex target lastOf scope request current.1 current.2)
    crypto codec serverKid bounds query ledger (before, word)
  rw [← QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  exact (isQueryBoundP_map_iff _ _ _).mpr closed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowG_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowG_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_lower_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_lower_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_native_ledger_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_native_ledger_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowG_count includes [
  OracleComp.isQueryBoundP_query_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_lower_count includes [
  OracleComp.isQueryBoundP_query_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_count includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_lower_count,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowG_count]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_count]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_native_ledger_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_ledger_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.lowered_lowG_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
