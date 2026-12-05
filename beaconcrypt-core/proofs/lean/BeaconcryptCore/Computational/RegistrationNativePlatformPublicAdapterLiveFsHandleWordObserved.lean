-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordNativeLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRootLeaf
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordEffects
import BeaconcryptCore.Computational.RegistrationNativeKemBackend
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
/-! Each live low call records its original Fixed-guarded root observations while preserving the persistent Word trace and root cache. The combined carrier below matches the actual root-reference leaf and forwards all non-root work without changing the local observation list. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section Observed
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

abbrev OM := StateT (List (Option Handle) × StateH n source P KemSK)
  (OracleComp (CellService.Spec + unifSpec))

/-- Ordinary work preserves the local per-call observations and all reached persistent state. -/
noncomputable def liftObservedH
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

/-- The original low-call observation list starts empty and is returned alongside the actual low reply. -/
noncomputable def runObservedH
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (Value × List (Option Handle)) := fun before =>
  (fun result => ((result.1, result.2.1), result.2.2)) <$> work.run ([], before)

/-- Calls without an observed root return the empty local observation list and the exact complete state reached by their work. -/
theorem runObservedH_lift
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) :
    (runObservedH (liftObservedH work)).run before =
      (fun result => ((result.1, []), result.2)) <$> work.run before := by
  simp only [runObservedH, liftObservedH, StateT.run, Functor.map_map]

end Observed
#guard_full_output_values runObservedH_lift includes [runObservedH, liftObservedH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.OM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.OM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.runObservedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.runObservedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.runObservedH_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.runObservedH_lift
