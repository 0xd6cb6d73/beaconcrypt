-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents

/-! Word-class bills of the canonical initial client. Every ordinary public query issues at most one low Word command, of the native class that has the same index as its public class. An accepted challenge issues one Build-class low command and a refused one issues none, so the challenge is charged to the Build allowance. A live read issues one Word read and no low command. Summing over the adversary's queries, the original public caps and the read cap of `LiveFsInitialEvents.LiveRespects` bound the low commands of every Word class and the Word reads of the complete initial client program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (initialUpper)
open RegistrationNativePlatformPublicAdapterLiveFsCtxBounds (wordClass lowG_count)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects publicKind)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (Low StateG VSpec VQuery lowG readK)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG initialClientGI lowViewG lowG_lowViewG readT)

/-- The public query class with the same index as a native Word class. -/
def initialKind (index : Fin 12) : Fin 14 := Fin.castLE (by decide) index

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialKind' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialKind

/-- The Word-class caps of the initial client: the original public cap of the class with the same index. The challenge shares the Build cap. -/
def initialCap (budget : PqxdhDeploymentInterface.Budget) (index : Fin 12) : Nat :=
  budget.cap (initialKind index)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialCap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialCap

variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

private theorem ordinary_kind (ordinary : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (index : Fin 12) :
    RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl ordinary)) = index ↔
      publicKind (source := source) (KemSK := KemSK) (initialKind index) (.inl (.inl ordinary)) = true := by
  have same := RegistrationNativeLedgerCaps.core_class (RegistrationNativePlatformPublicAdapterInterface.nativeCore ordinary)
  simp only [publicKind, decide_eq_true_eq, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, initialKind, Fin.ext_iff, Fin.val_castLE]
  rw [same]

private theorem build_kind (session : Nat) (left right : Slice U8) (payload : Option (Slice U8)) (index : Fin 12) :
    RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery
        (.inl (.inr (.build session payload)))) = index ↔
      publicKind (source := source) (KemSK := KemSK) (initialKind index) (.inl (.inr (.build session left right))) = true := by
  simp only [publicKind, decide_eq_true_eq, initialKind, Fin.ext_iff, Fin.val_castLE]
  exact Iff.rfl

private theorem lowViewG_count {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : StateG Root source KemSK) (index : Fin 12) :
    ((lowViewG lastOf scope query).run before).IsQueryBoundP (fun request => wordClass request = some index)
      (if RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) = index then 1 else 0) := by
  have low := lowG_count lastOf scope query before index
  rw [← lowG_lowViewG, isQueryBoundP_map_iff] at low
  exact low

private theorem readK_word {Root ObsT : Type} (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateG Root source KemSK)
    (reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) (index : Fin 12) :
    (readK (ObsT := ObsT) refused request before reply).IsQueryBoundP (fun query => wordClass query = some index) 0 := by
  cases reply with
  | policy => exact isQueryBoundP_pure _ _ _
  | stopped => exact isQueryBoundP_pure _ _ _
  | value reply => exact isQueryBoundP_pure _ _ _
  | kem handle =>
    cases handle with
    | none => simp [readK]
    | some handle =>
      by_cases refusedHandle : refused = some handle <;> simp [readK, refusedHandle, wordClass]
      erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro impossible
      cases impossible

private theorem readT_word {Root ObsT : Type} (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateG Root source KemSK) (index : Fin 12) :
    ((readT (ObsT := ObsT) transcript refused request).run before).IsQueryBoundP (fun query => wordClass query = some index) 0 := by
  dsimp only [readT, StateT.run]
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (fun impossible => by cases impossible), fun actual => ?_⟩
  change (readK refused request before actual).IsQueryBoundP (fun query => wordClass query = some index) 0
  exact readK_word refused request before actual index

/-- One initial query issues at most one low Word command of each class, and only when the query is charged to the public class with the same index. An accepted challenge is one Build command; refused challenges and reads issue no low command. -/
theorem initial_query_word {Root ObsT : Type} (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : StateGI Root source KemSK) (index : Fin 12) :
    ((initialG lastOf refused bit query).run before).IsQueryBoundP (fun request => wordClass request = some index)
      (if publicKind (source := source) (KemSK := KemSK) (initialKind index) query = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have low := lowG_count lastOf none (.inl ordinary) before.core index
      simp only [ordinary_kind (source := source) (KemSK := KemSK)] at low
      simpa only [initialG, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using low
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run]
        split
        · have low := lowViewG_count lastOf none
            (.inl (.inr (.build session (some (if bit then right else left))))) before.core index
          simp only [build_kind (source := source) (KemSK := KemSK) session left right] at low
          simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using low
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    have read := readT_word (ObsT := ObsT)
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript)
      refused request before.core index
    simpa only [initialG, StateT.run, bind_pure_comp, isQueryBoundP_map_iff, publicKind, Bool.false_eq_true,
      ite_false] using read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_query_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_query_word

private theorem lowG_reads {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : StateG Root source KemSK) :
    ((lowG lastOf scope query).run before).IsQueryBoundP
      (fun request => match request with | .read _ _ => True | _ => False) 0 := by
  simp [lowG, StateT.run]

private theorem lowViewG_reads {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : StateG Root source KemSK) :
    ((lowViewG lastOf scope query).run before).IsQueryBoundP
      (fun request => match request with | .read _ _ => True | _ => False) 0 := by
  have low := lowG_reads lastOf scope query before
  rw [← lowG_lowViewG, isQueryBoundP_map_iff] at low
  exact low

private theorem readK_reads {Root ObsT : Type} (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateG Root source KemSK)
    (reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :
    (readK (ObsT := ObsT) refused request before reply).IsQueryBoundP
      (fun query => match query with | .read _ _ => True | _ => False) 0 := by
  cases reply with
  | policy => exact isQueryBoundP_pure _ _ _
  | stopped => exact isQueryBoundP_pure _ _ _
  | value reply => exact isQueryBoundP_pure _ _ _
  | kem handle =>
    cases handle with
    | none => simp [readK]
    | some handle =>
      by_cases refusedHandle : refused = some handle <;> simp [readK, refusedHandle]
      erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro impossible
      cases impossible

private theorem readT_reads {Root ObsT : Type} (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateG Root source KemSK) :
    ((readT (ObsT := ObsT) transcript refused request).run before).IsQueryBoundP
      (fun query => match query with | .read _ _ => True | _ => False) 1 := by
  dsimp only [readT, StateT.run]
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr Nat.zero_lt_one, fun actual => ?_⟩
  exact (readK_reads refused request before actual).mono (Nat.zero_le _)

/-- One initial query issues at most one Word read, and only when it is a live read of the adversary. -/
theorem initial_query_reads {Root ObsT : Type} (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : StateGI Root source KemSK) :
    ((initialG lastOf refused bit query).run before).IsQueryBoundP
      (fun request => match request with | .read _ _ => True | _ => False) (if query.isRight = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simpa only [initialG, StateT.run, bind_pure_comp, isQueryBoundP_map_iff, Sum.isRight_inl, Bool.false_eq_true,
        ite_false] using lowG_reads lastOf none (.inl ordinary) before.core
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run, Sum.isRight_inl, Bool.false_eq_true, ite_false]
        split
        · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
            lowViewG_reads lastOf none (.inl (.inr (.build session (some (if bit then right else left))))) before.core
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    simpa only [initialG, StateT.run, bind_pure_comp, isQueryBoundP_map_iff, Sum.isRight_inr, ite_true] using
      readT_reads (ObsT := ObsT)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript)
        refused request before.core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_query_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_query_reads

/-- Under the original public caps and read cap, the complete initial client program at every publication issues at most `initialCap budget index` low Word commands of class `index`, with the accepted challenge counted as one Build command, and at most `qRead` Word reads. These are exactly the source-cap and read-cap hypotheses of the generic CTX resource theorem. -/
theorem initial_word_class_bounds {Value : Type} (budget : PqxdhDeploymentInterface.Budget) (target : Session budget)
    (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    (∀ publication (word : Fin 12),
      ((simulateQ (initialUpper target bit publication) (adversary publication)).run initialClientGI).IsQueryBoundP
        (fun query => wordClass query = some word) (initialCap budget word)) ∧
    (∀ publication,
      ((simulateQ (initialUpper target bit publication) (adversary publication)).run initialClientGI).IsQueryBoundP
        (fun query => match query with | .read _ _ => True | _ => False) qRead) := by
  refine ⟨fun publication word => ?_, fun publication => ?_⟩
  · exact ((bounded publication).1 (initialKind word)).simulateQ_run_of_step
      (impl := initialUpper target bit publication)
      (fun query charged current => by
        have step := initial_query_word RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          (some target.2.val) bit query current word
        simp only [charged, ↓reduceIte] at step
        exact step)
      (fun query quiet current => by
        have step := initial_query_word RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          (some target.2.val) bit query current word
        simp only [quiet, Bool.false_eq_true, ↓reduceIte] at step
        exact step)
      initialClientGI
  · exact (bounded publication).2.simulateQ_run_of_step
      (impl := initialUpper target bit publication)
      (fun query charged current => by
        have step := initial_query_reads RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          (some target.2.val) bit query current
        simp only [charged, ↓reduceIte] at step
        exact step)
      (fun query quiet current => by
        have step := initial_query_reads RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          (some target.2.val) bit query current
        simp only [quiet, Bool.false_eq_true, ↓reduceIte] at step
        exact step)
      initialClientGI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_word_class_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_word_class_bounds

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
