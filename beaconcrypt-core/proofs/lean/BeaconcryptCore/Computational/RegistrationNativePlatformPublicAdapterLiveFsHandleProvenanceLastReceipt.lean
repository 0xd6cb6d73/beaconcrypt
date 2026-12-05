-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceByteLayer
/-! Finish selects a handle and source coordinate from one matched present receipt. The literal None coordinate replaces earlier coordinates, absent replies keep their positions, and actual low-query chronology supplies the alignment internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

def lastPairH (reported : ReportH) : Option RootO :=
  reported.foldl (fun previous entry => match entry.1 with
    | none => previous
    | some handle => some (handle, entry.2)) none

theorem lastO_report (reported : ReportH) : lastO (reported.map Prod.fst, reported) = lastPairH reported := by
  induction reported using List.reverseRecOn with
  | nil => rfl
  | append_singleton previous final ih =>
      obtain ⟨reply, coordinate⟩ := final
      cases reply <;> simp [lastO, lastTagH, lastPairH,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last, List.map_append, List.foldl_append] at ih ⊢
      exact ih

theorem lastPairH_mem (reported : ReportH) (value : RootO) (selected : lastPairH reported = some value) :
    (some value.1, value.2) ∈ reported := by
  revert selected
  induction reported using List.reverseRecOn with
  | nil => simp [lastPairH]
  | append_singleton previous final ih =>
      intro selected
      obtain ⟨reply, coordinate⟩ := final
      cases reply with
      | none =>
          have old : lastPairH previous = some value := by
            simpa [lastPairH, List.foldl_append] using selected
          exact List.mem_append_left _ (ih old)
      | some handle =>
          have same : (handle, coordinate) = value := by
            apply Option.some.inj
            simpa [lastPairH, List.foldl_append] using selected
          rw [← same]
          simp

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

theorem low_last_origin (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : WordStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg index parsed query).run before.1))
    (value : RootO) (selected : lastO (result.1.2, reportH before.1.1.2.2 result.2.1.2.2) = some value) :
    Origin index (labelsH result.2.1.2.2) value := by
  have facts := low_facts cfg index parsed query before.1 before.2 result prior.original prior.chronology prior.tokens supported
  obtain ⟨suffix, appended, observed⟩ := facts.1.appended
  change result.2.1.2.2 = before.1.1.2.2 ++ suffix at appended
  have reported : reportH before.1.1.2.2 result.2.1.2.2 = suffix.map (fun entry => (entry.reply, coordinateH entry)) := by
    simp only [reportH, appended, List.drop_left]
  have observations : result.1.2 = suffix.map WordReadH.reply := by
    simpa only [List.nil_append] using observed
  have matched : lastPairH (suffix.map (fun entry => (entry.reply, coordinateH entry))) = some value := by
    rw [← lastO_report]
    simpa only [reported, observations, List.map_map, Function.comp_def] using selected
  obtain ⟨entry, inside, same⟩ := List.mem_map.mp (lastPairH_mem _ value matched)
  have recorded : entry ∈ result.2.1.2.2 := by
    rw [appended]
    exact List.mem_append_right _ inside
  have coordinate : coordinateH entry = value.2 := congrArg Prod.snd same
  have classified := receipt_origin cfg.setup.hmac index result.2
    (source_low_inv cfg index parsed query before.1 result prior.original supported)
    (facts.1.chronology prior.chronology) entry recorded value.1 (congrArg Prod.fst same)
  simpa only [coordinate] using classified

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastPairH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastPairH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_report

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastPairH_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastPairH_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_last_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_last_origin
