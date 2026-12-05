-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceErase
/-! Proof-only rendering preserves exact receipt coordinates and the distinct Accept final-entry and Finish last-present selectors, including literal resets. It maps the complete observer carrier to the original tagged byte carrier. -/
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

open PqxdhCorrelatedExtractFamily (Message)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (View)

noncomputable def realizeRootO (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (value : RootO) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.RootT :=
  (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) value.1, value.2)

noncomputable def realizeObsO (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (obs : ObsO) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ObsT :=
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root)) obs.1,
    renderReport crypto root obs.2)

noncomputable def projectWordO (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : WordStateO n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState
      (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache :=
  let projected := projW crypto root before.1
  ((projected.1, before.2), projected.2)

theorem final_coordinate_render (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (reported : ReportH) :
    ((renderReport crypto root reported).getLast?.bind Prod.snd) = reported.getLast?.bind Prod.snd := by
  simp only [renderReport, List.getLast?_map]
  cases reported.getLast? <;> rfl

theorem lastTag_render (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (reported : ReportH) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag (renderReport crypto root reported) =
      lastTagH reported := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag, renderReport, List.foldl_map, lastTagH]
  congr 1
  funext previous entry
  cases entry.1 <;> rfl

theorem lastO_render (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (obs : ObsO) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf (realizeObsO crypto root obs) =
      (lastO obs).map (realizeRootO crypto root) := by
  simp only [realizeObsO, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last_source, lastTag_render,
    lastO, Option.map_map]
  rfl

theorem tagViewH_render (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (tags : TagsO) (view : View Handle) :
    mapViewG (realizeRootO crypto root) (tagViewH tags view) =
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView tags
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root)) view) := by
  obtain ⟨parsed, depth, roster, tokens⟩ := view
  simp only [mapViewG, tagViewH, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView,
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView, View.mk.injEq, true_and]
  funext token
  cases tokens token <;> rfl

theorem tokenUpdate_render (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (obs : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (reported : ReportH) (tags : TagsO) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate
      (n := n) (source := source) (KemSK := KemSK) (.inl (.inl (parsed, query))) (reply, obs)
      (renderReport crypto root reported) tags = tokenUpdateH query reply reported tags := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate,
      tokenUpdateH, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.acceptTag, acceptTagH,
      final_coordinate_render]
    rfl
  · rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.realizeRootO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.realizeRootO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.realizeObsO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.realizeObsO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.projectWordO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.projectWordO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.final_coordinate_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.final_coordinate_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastTag_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastTag_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdate_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdate_render
