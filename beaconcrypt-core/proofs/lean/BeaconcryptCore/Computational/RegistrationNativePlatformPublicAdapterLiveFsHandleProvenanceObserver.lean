-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientNatural
/-! The world-free observer executes the actual opaque Word handler once and adds deterministic source coordinates and token metadata. Its roots retain private constructors, with no selected-root bytes or extra service calls. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (View VSpec StateG)

abbrev RootO := Handle × Option Message
abbrev ObsO := List (Option Handle) × ReportH
abbrev TagsO := Nat → Option Message
abbrev WordStateO (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateH n source P KemSK × TagsO
abbrev ClientStateO (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateG RootO source KemSK × WordStateO n source P KemSK

def tagViewH (tags : TagsO) (view : View Handle) : View RootO :=
  ⟨view.parsed, view.depth, view.roster, fun token => (view.tokens token).map fun handle => (handle, tags token)⟩

def lastTagH (reported : ReportH) : Option Message :=
  reported.foldl (fun previous entry => match entry.1 with
    | none => previous
    | some _ => entry.2) none

def lastO (obs : ObsO) : Option RootO :=
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last obs.1).map fun handle => (handle, lastTagH obs.2)

theorem lastO_erase (obs : ObsO) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last obs.1 = (lastO obs).map Prod.fst := by
  simp [lastO, Option.map_map, Function.comp_def]

theorem tagViewH_erase (tags : TagsO) (view : View Handle) : mapViewG Prod.fst (tagViewH tags view) = view := by
  obtain ⟨parsed, depth, roster, tokens⟩ := view
  simp only [mapViewG, tagViewH, View.mk.injEq, true_and]
  funext token
  cases tokens token <;> rfl

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

noncomputable def wordO : QueryImpl (VSpec RootO ObsO source KemSK)
    (StateT (WordStateO n source P KemSK) (OracleComp CellSpec))
  | .view => fun before => (fun result => (tagViewH before.2 result.1, result.2, before.2)) <$>
      (wordH cfg index target .view).run before.1
  | .low parsed query => fun before => (fun result =>
      let reported := reportH before.1.1.2.2 result.2.1.2.2
      ((result.1.1, (result.1.2, reported)), result.2, tokenUpdateH query result.1.1 reported before.2)) <$>
        (wordH cfg index target (.low parsed query)).run before.1
  | .read transcript request => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (wordH cfg index target (.read transcript request)).run before.1
  | .kem handle => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (wordH cfg index target (.kem handle)).run before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.RootO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.RootO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ObsO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ObsO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TagsO' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TagsO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.WordStateO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.WordStateO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientStateO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientStateO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastTagH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastTagH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lastO_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagViewH_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO
