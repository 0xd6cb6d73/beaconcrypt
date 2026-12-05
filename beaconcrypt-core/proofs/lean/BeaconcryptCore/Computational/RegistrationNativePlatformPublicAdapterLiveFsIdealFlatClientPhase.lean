-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest

/-! The original mode adapter and low compiler retain the actual ledger callback and commit its returned ledger into the reached client. These run equations expose the real first-test draw and all lower effects without replacing a callback or requiring a caller frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger
  (ledgerImplWith handlerWith originalHandlerWith ledgerLowGWith ledgerGWith)
variable {Reader Response Root ObsT T : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The actual outer callback commits exactly its returned native ledger into the same reached full client and lower state. -/
theorem ledger_low_run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK × T) :
    (stack (ledgerLowGWith draw lastOf crypto serverKid bounds) implementation query).run before =
      (fun result => (result.1.1, ({ result.2.1 with ledger := result.1.2 }, result.2.2))) <$>
        (simulateQ (stack (lowG lastOf (scopeG query before.1)) implementation)
          ((originalHandlerWith draw crypto codecP serverKid bounds .P query).run before.1.ledger)).run before := by
  rw [stack_apply]
  have low : (ledgerLowGWith draw lastOf crypto serverKid bounds query).run before.1 =
      (fun result => (result.1.1, { result.2 with ledger := result.1.2 })) <$>
        (simulateQ (lowG lastOf (scopeG query before.1))
          ((originalHandlerWith draw crypto codecP serverKid bounds .P query).run before.1.ledger)).run before.1 := by
    simp only [ledgerLowGWith, StateT.run, bind_pure_comp]
    rfl
  rw [low, simulateQ_map, StateT.run_map, stack_run]
  simp only [Functor.map_map]

/-- A public secrecy callback forwards the exact converted byte lists through the native ledger and original low compiler. -/
theorem secrecy_run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (secrecy : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : RegistrationNativeLedger.State) :
    (originalHandlerWith draw crypto codec serverKid bounds .P (.inr secrecy)).run before =
      (fun result => (result.1, RegistrationNativeLedger.State.mk result.2
        (before.transcript ++ [⟨.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy), result.1⟩]))) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower ∘ₛ RegistrationNativeLedger.legacyLift)
          ((ledgerImplWith draw crypto codec serverKid bounds
            (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy))).run before.ledger) := by
  unfold originalHandlerWith
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run]
  have observed : RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inr secrecy) =
      (RegistrationNativeInterface.FullSpec.query
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy)) :
          OracleComp RegistrationNativeInterface.FullSpec _) := by
    change simulateQ RegistrationNativeInterface.observeFull
      (RegistrationNativeInterface.FullSuccessSpec.query
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy))) = _
    exact simulateQ_spec_query RegistrationNativeInterface.observeFull _
  have executed : simulateQ (handlerWith draw crypto codec serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inr secrecy)) =
      handlerWith draw crypto codec serverKid bounds
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy)) :=
    (congrArg (simulateQ (handlerWith draw crypto codec serverKid bounds)) observed).trans
      (simulateQ_spec_query (handlerWith draw crypto codec serverKid bounds) _)
  rw [executed]
  change simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    ((handlerWith draw crypto codec serverKid bounds
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy))).run before) = _
  simp only [handlerWith, StateT.run, simulateQ_map, ← QueryImpl.simulateQ_compose]

/-- The public trigger uses the same original native byte-list conversion and ignores every ordinary query. -/
noncomputable def publicAdmitted : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain → Bool
  | .inl _ => false
  | .inr secrecy => RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy))

/-- The actual ordinary callback preserves its original public projection and native transcript without using the test draw. -/
theorem core_run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (core : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : RegistrationNativeLedger.State) :
    (originalHandlerWith draw crypto codec serverKid bounds .P (.inl core)).run before =
      (fun answer => (RegistrationNativeInterface.project .P
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer,
        RegistrationNativeLedger.record before
          ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core), answer⟩)) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
          (RegistrationNativeInterface.Spec.query
            (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) := by
  unfold originalHandlerWith
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run]
  have observed : RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inl core) =
      (fun answer => RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer) <$>
        (RegistrationNativeInterface.FullSpec.query
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) :
            OracleComp RegistrationNativeInterface.FullSpec _) := by
    change simulateQ RegistrationNativeInterface.observeFull
      (RegistrationNativeInterface.FullSuccessSpec.query
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core))) = _
    refine (simulateQ_spec_query RegistrationNativeInterface.observeFull _).trans ?_
    cases core with
    | inl coin =>
        change (RegistrationNativeInterface.FullSpec.query (.inl (.inl coin)) :
          OracleComp RegistrationNativeInterface.FullSpec (Fin (coin + 1))) =
          (fun answer : Fin (coin + 1) => answer) <$>
            RegistrationNativeInterface.FullSpec.query (.inl (.inl coin))
        exact (id_map _).symm
    | inr command =>
        simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativeInterface.observeFull, RegistrationNativeInterface.project, bind_pure_comp]
  have executed : simulateQ (handlerWith draw crypto codec serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inl core)) =
      (fun answer => RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer) <$>
        handlerWith draw crypto codec serverKid bounds
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) :=
    (congrArg (simulateQ (handlerWith draw crypto codec serverKid bounds)) observed).trans
      ((simulateQ_map (handlerWith draw crypto codec serverKid bounds)
        (RegistrationNativeInterface.FullSpec.query
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)))
        (fun answer => RegistrationNativeInterface.project .P
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer)).trans
        (congrArg (fun action => (fun answer => RegistrationNativeInterface.project .P
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer) <$> action)
          (simulateQ_spec_query (handlerWith draw crypto codec serverKid bounds) _)))
  have nativeRun := (congrArg (fun action => action.run before) executed).trans
    (StateT.run_map (fun answer => RegistrationNativeInterface.project .P
      (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) answer)
      (handlerWith draw crypto codec serverKid bounds
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core))) before)
  have compiled := (congrArg (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower) nativeRun).trans
    (simulateQ_map RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      ((handlerWith draw crypto codec serverKid bounds
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core))).run before)
      (fun result => (RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore core)) result.1, result.2)))
  simpa only [handlerWith, StateT.run, simulateQ_map, Functor.map_map] using compiled

/-- Every public callback after the first tested session is independent of the supplied new-test draw. -/
theorem original_after (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : RegistrationNativeLedger.State) (session : PqxdhDeploymentSecrecy.TestState)
    (present : before.ledger.test = some session) :
    (originalHandlerWith left crypto codec serverKid bounds .P query).run before =
      (originalHandlerWith right crypto codec serverKid bounds .P query).run before := by
  cases query with
  | inl core => rw [core_run, core_run]
  | inr secrecy =>
      rw [secrecy_run, secrecy_run,
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_after
          crypto codec serverKid bounds left right _ before.ledger session present]

/-- Every public nontriggering callback is independent of the supplied draw in either phase. -/
theorem original_quiet (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : RegistrationNativeLedger.State) (quiet : publicAdmitted query = false) :
    (originalHandlerWith left crypto codec serverKid bounds .P query).run before =
      (originalHandlerWith right crypto codec serverKid bounds .P query).run before := by
  cases query with
  | inl core => rw [core_run, core_run]
  | inr secrecy =>
      rw [secrecy_run, secrecy_run,
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_quiet
          crypto codec serverKid bounds left right _ before.ledger quiet]

private theorem map_result {J A B : Type} {spec : OracleSpec J}
    (f : A → B) (work : OracleComp spec A) (result : B)
    (reached : result ∈ support (f <$> work)) :
    ∃ actual ∈ support work, f actual = result := by
  simpa only [support_map, Set.mem_image] using reached

private theorem source_result {J K A : Type} {spec : OracleSpec J} {lower : OracleSpec K}
    (implementation : QueryImpl spec (OracleComp lower)) (work : OracleComp spec A)
    (result : A) (reached : result ∈ support (simulateQ implementation work)) :
    result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using reached
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, support_bind,
        Set.mem_iUnion, exists_prop] at reached ⊢
      obtain ⟨answer, _, continued⟩ := reached
      exact ⟨answer, mem_support_query query answer, ih answer continued⟩

/-- The actual public mode/low compiler preserves the exact supported first-test phase equation. -/
theorem original_phase (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : RegistrationNativeLedger.State)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((originalHandlerWith draw crypto codec serverKid bounds .P query).run before)) :
    result.2.ledger.test.isNone = (before.ledger.test.isNone && !publicAdmitted query) := by
  cases query with
  | inl core =>
      rw [core_run] at reached
      obtain ⟨answer, _, rfl⟩ := map_result _ _ result reached
      simp only [publicAdmitted, Bool.not_false, Bool.and_true]
      rfl
  | inr secrecy =>
      rw [secrecy_run] at reached
      obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase
        crypto codec serverKid bounds draw _ before.ledger actual
        (source_result _ _ actual called)

/-- The returned outer ledger determines the phase after actual full-state low execution and its same-current-state commit. -/
theorem ledger_low_phase (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × (StateG Root source KemSK × T))
    (reached : result ∈ support
      ((stack (ledgerLowGWith draw lastOf crypto serverKid bounds) implementation query).run before)) :
    result.2.1.ledger.ledger.test.isNone = (before.1.ledger.ledger.test.isNone && !publicAdmitted query) := by
  rw [ledger_low_run] at reached
  obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
  apply original_phase draw crypto codecP serverKid bounds query before.1.ledger actual.1
  apply OracleComp.support_simulateQ_run'_subset
    (stack (lowG lastOf (scopeG query before.1)) implementation) _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨actual, called, rfl⟩

/-- The entire public/read client is draw-independent after its actual tested session exists. -/
theorem client_after (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK × T) (session : PqxdhDeploymentSecrecy.TestState)
    (present : before.1.ledger.ledger.test = some session) :
    (stack (ledgerGWith left lastOf crypto serverKid bounds refused) implementation query).run before =
      (stack (ledgerGWith right lastOf crypto serverKid bounds refused) implementation query).run before := by
  cases query with
  | inl publicQuery =>
      change (stack (ledgerLowGWith left lastOf crypto serverKid bounds) implementation publicQuery).run before =
        (stack (ledgerLowGWith right lastOf crypto serverKid bounds) implementation publicQuery).run before
      rw [ledger_low_run, ledger_low_run,
        original_after left right crypto codecP serverKid bounds publicQuery before.1.ledger session present]
  | inr request => rfl

/-- The complete actual nontriggering client callback ignores the draw, retaining every real lower effect. -/
theorem client_quiet (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK × T)
    (quiet : (match query with | .inl publicQuery => publicAdmitted publicQuery | .inr _ => false) = false) :
    (stack (ledgerGWith left lastOf crypto serverKid bounds refused) implementation query).run before =
      (stack (ledgerGWith right lastOf crypto serverKid bounds refused) implementation query).run before := by
  cases query with
  | inl publicQuery =>
      change (stack (ledgerLowGWith left lastOf crypto serverKid bounds) implementation publicQuery).run before =
        (stack (ledgerLowGWith right lastOf crypto serverKid bounds) implementation publicQuery).run before
      rw [ledger_low_run, ledger_low_run,
        original_quiet left right crypto codecP serverKid bounds publicQuery before.1.ledger quiet]
  | inr request => rfl

/-- Every supported full client callback obeys the same original first-test phase law, including arbitrary live reads. -/
theorem client_phase (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Range query × (StateG Root source KemSK × T))
    (reached : result ∈ support
      ((stack (ledgerGWith draw lastOf crypto serverKid bounds refused) implementation query).run before)) :
    result.2.1.ledger.ledger.test.isNone = (before.1.ledger.ledger.test.isNone &&
      !(match query with | .inl publicQuery => publicAdmitted publicQuery | .inr _ => false)) := by
  cases query with
  | inl publicQuery => exact ledger_low_phase draw lastOf crypto serverKid bounds implementation publicQuery before result reached
  | inr request =>
      rw [stack_apply] at reached
      obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
      have held := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame
        refused request implementation before.1 before.2 actual called
      simp only [held, Bool.not_false, Bool.and_true]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_phase

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run includes [QueryImpl.simulateQ_mapStateTBase_run, simulateQ_spec_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run includes [StateT.run_map, simulateQ_spec_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_after includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_after, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_quiet includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_after includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_after]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_quiet includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.original_quiet]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame]
