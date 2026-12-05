-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceRawAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh
/-! Source tags are read from the exact symbolic word and admitted request coordinate. These private labels ignore root bytes and commute with the existing handle-state projection. -/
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
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily (Admitted message)

/-- The coordinate of one actual handle-side root receipt, independent of its reply bytes. -/
def coordinateH (entry : WordReadH n source P KemSK) : Option Message :=
  match entry.word with
  | .literal _ => none
  | .atom => if Admitted entry.original then some (message entry.original) else none

/-- The complete chronological coordinate log, retaining repeated admitted atom requests. -/
def labelsH (trace : List (WordReadH n source P KemSK)) : List Message := trace.filterMap coordinateH

/-- Symbolic root references retain their atom coordinate; literals never receive a selected-origin tag. -/
def keyTag (key : Key) : Option Message :=
  match key.word with
  | .literal _ => none
  | .atom => some (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key)

/-- The exact appended fixed-request suffix, with handles and source tags at their original positions. -/
def reportH (before after : List (WordReadH n source P KemSK)) : List (Option Handle × Option Message) :=
  (after.drop before.length).map fun entry => (entry.reply, coordinateH entry)

theorem coordinate_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (entry : WordReadH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.coordinate (renderRead crypto root entry) = coordinateH entry := by
  rfl

theorem labels_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (trace : List (WordReadH n source P KemSK)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels (trace.map (renderRead crypto root)) = labelsH trace := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels, labelsH, List.filterMap_map, Function.comp_def, coordinate_render]

theorem coordinate_key (entry : WordReadH n source P KemSK) (admitted : Admitted entry.original) :
    coordinateH entry = keyTag (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key entry.original entry.word) := by
  cases kind : entry.word <;> simp only [coordinateH, kind, keyTag,
    RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key, admitted, ite_true,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message,
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message, List.Vector.toList_mk]

/-- Projection changes only reported handles to bytes; source tags remain the same coordinates. -/
noncomputable def renderReport (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (reported : List (Option Handle × Option Message)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Report :=
  reported.map fun item => ((match item.1 with
    | none => core.option.Option.None
    | some handle => core.option.Option.Some
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) handle).bytes), item.2)

theorem report_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before after : List (WordReadH n source P KemSK)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report
      (before.map (renderRead crypto root)) (after.map (renderRead crypto root)) =
      renderReport crypto root (reportH before after) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report, List.length_map,
    ← List.map_drop, List.map_map, renderReport, reportH, Function.comp_def]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinateH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.labelsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.labelsH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.keyTag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.keyTag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.reportH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.reportH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinate_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinate_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.labels_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.labels_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinate_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coordinate_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.renderReport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.renderReport
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.report_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.report_render
