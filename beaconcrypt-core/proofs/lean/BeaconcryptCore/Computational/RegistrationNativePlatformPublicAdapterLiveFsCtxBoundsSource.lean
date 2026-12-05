-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBills

/-! Exact class and plaintext bills pass through the actual cell evaluator and Known compiler. Every concrete client allowance is supplied internally, with the full compiled result retained before output projections. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
private theorem all_queries_map {ι X Y : Type} {spec : OracleSpec ι}
    (work : OracleComp spec X) (f : X → Y) (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (fits : work.AllQueriesSatisfy predicate) : (f <$> work).AllQueriesSatisfy predicate := by
  have zero := (isQueryBoundP_zero_iff work predicate).mpr fits
  have mapped := (isQueryBoundP_map_iff work f 0).mpr zero
  exact (isQueryBoundP_zero_iff _ predicate).mp mapped

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The literal evaluator and compiler preserve the internally supplied actual adaptive client class bill at every incoming allocation counter. -/
theorem compiled_client_class (kind : QueryClass)
    (ctxCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) (next : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells ctxCrypto world stop direction depth)
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused) work).run before)).run word))).run next).IsQueryBoundP
      (classPredicate kind) (publicBill kind budget) :=
  compiler_class_bound kind _ _
    (evaluate_class_bound kind ctxCrypto world stop direction depth _ _
      (client_program_class kind cfg rootIndex target lastOf crypto serverKid bounds refused work qRead respects before word)) next

/-- Actual entered plaintexts fit the original public cap through both compiler layers, with no caller size or source certificate. -/
theorem compiled_client_fits
    (ctxCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) (next : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells ctxCrypto world stop direction depth)
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused) work).run before)).run word))).run next).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  apply compiler_plaintext_fits
  apply evaluate_plaintext_fits
  exact (client_program_fits cfg rootIndex target lastOf crypto serverKid bounds refused work before word).mono
    (fun query fits => Nat.le_trans fits (Nat.le_max_left _ _))

/-- Before any output-state erasure, the concrete compiled client has the required public hash, selectedSeal, raw and cumulative-byte bills. -/
theorem compiled_client_bounds
    (ctxCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) (next : Nat) :
    let result := (simulateQ Known.compiler (simulateQ (evaluateCells ctxCrypto world stop direction depth)
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused) work).run before)).run word))).run next
    result.IsQueryBoundP HashRoute (qHashRun budget qRead) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) (qSeal budget) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) (qRaw budget) ∧ PlaintextBound result (qBytes bounds budget) := by
  dsimp only
  have hash := compiled_client_class .hash ctxCrypto world stop direction depth cfg rootIndex target lastOf
    crypto serverKid bounds refused work qRead respects before word next
  have selectedSeal := compiled_client_class .seal ctxCrypto world stop direction depth cfg rootIndex target lastOf
    crypto serverKid bounds refused work qRead respects before word next
  have raw := compiled_client_class .raw ctxCrypto world stop direction depth cfg rootIndex target lastOf
    crypto serverKid bounds refused work qRead respects before word next
  rw [bill_seal_eq] at selectedSeal
  rw [bill_raw_eq] at raw
  refine ⟨hash.mono (bill_hash_le budget qRead), selectedSeal, raw, ?_⟩
  exact plaintext_of_seals _ _ _ selectedSeal
    (compiled_client_fits ctxCrypto world stop direction depth cfg rootIndex target lastOf
      crypto serverKid bounds refused work before word next)

variable {R : Type}
variable [BeaconcryptCore.Refinement.PublicWrapperPlatform.Material]
variable [BeaconcryptCore.Refinement.PublicWrapperPlatform.Platform]
variable [BeaconcryptCore.Refinement.AdapterInitEdPrimitive.Operations]

/-- The literal initialized record service uses its own Ready/publication, original empty client and previous platform state. Its class allowance is supplied internally. -/
theorem ready_client_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.InitializedWord.clientWork cfg rootIndex target
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
        ready.initial.public.serverKeyId bounds (some target.2.val))
      (adversary ready.initial.public) RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH previous ready).IsQueryBoundP
      (servicePredicate kind) (publicBill kind budget) := by
  rw [Component.InitializedWord.client_work_run, isQueryBoundP_map_iff]
  exact client_program_class kind (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target _ cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val)
    (adversary ready.initial.public) qRead (respects ready.initial.public) _ _

/-- Every actual entered plaintext of that initialized service retains its representation bound, without a caller fit condition. -/
theorem ready_client_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.InitializedWord.clientWork cfg rootIndex target
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
        ready.initial.public.serverKeyId bounds (some target.2.val))
      (adversary ready.initial.public) RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH previous ready).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rw [Component.InitializedWord.client_work_run]
  apply all_queries_map
  exact client_program_fits (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target _ cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val)
    (adversary ready.initial.public) _ _

/-- The actual concrete record CTX constructor preserves the same initialized execution and original returned client coordinate. -/
theorem record_ready_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.ClientRun.recordCtxRun cfg rootIndex target world stop direction depth previous ready bounds adversary).IsQueryBoundP
      (classPredicate kind) (publicBill kind budget) := by
  unfold Component.ClientRun.recordCtxRun Component.ClientRun.ctxRun Component.ClientRun.ctxRunFull
  rw [isQueryBoundP_map_iff]
  exact compiler_class_bound kind _ _
    (evaluate_class_bound kind cfg.setup.source world stop direction depth _ _
      (ready_client_class kind cfg rootIndex target bounds adversary qRead respects previous ready)) 0

/-- The actual record CTX output projection changes no entered plaintext or source query. -/
theorem record_ready_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.ClientRun.recordCtxRun cfg rootIndex target world stop direction depth previous ready bounds adversary).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  unfold Component.ClientRun.recordCtxRun Component.ClientRun.ctxRun Component.ClientRun.ctxRunFull
  apply all_queries_map
  apply compiler_plaintext_fits
  apply evaluate_plaintext_fits
  exact (ready_client_fits cfg rootIndex target bounds adversary previous ready).mono
    (fun query fits => Nat.le_trans fits (Nat.le_max_left _ _))

/-- This is the complete actual record CTX call at the same Ready, including the original output projection and public cumulative-byte allowance. -/
theorem record_ready_bounds
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    let result := Component.ClientRun.recordCtxRun cfg rootIndex target world stop direction depth previous ready bounds adversary
    result.IsQueryBoundP HashRoute (qHashRun budget qRead) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) (qSeal budget) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) (qRaw budget) ∧ PlaintextBound result (qBytes bounds budget) := by
  dsimp only
  have hash := record_ready_class .hash cfg rootIndex target world stop direction depth bounds adversary qRead respects previous ready
  have selectedSeal := record_ready_class .seal cfg rootIndex target world stop direction depth bounds adversary qRead respects previous ready
  have raw := record_ready_class .raw cfg rootIndex target world stop direction depth bounds adversary qRead respects previous ready
  rw [bill_seal_eq] at selectedSeal
  rw [bill_raw_eq] at raw
  refine ⟨hash.mono (bill_hash_le budget qRead), selectedSeal, raw, ?_⟩
  exact plaintext_of_seals _ _ _ selectedSeal
    (record_ready_fits cfg rootIndex target world stop direction depth bounds adversary previous ready)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_bounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_bounds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiled_client_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_hash_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ready_client_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals]
