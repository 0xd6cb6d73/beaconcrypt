-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared
/-! The literal prepared root client retains the exact WordRead chronology internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (native : Native (n := n) (source := source) (P := P)) (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool)

/-- Keep the same sampler, template, result and complete private Word state for source selection. -/
noncomputable def traced : OracleComp PqxdhCorrelatedExpand.RootSpec
    (Bool × WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept) template).run (cold native)

/-- The actual prepared root client with private query logging is exactly the same execution with its WordRead coordinate projection. -/
theorem source_log :
    (simulateQ handler (RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient count selected selectedAccept native template)).run [] =
      (fun result => (result.1, labels result.2.2.2)) <$> traced setup checks ambient count selected selectedAccept native template := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client
    RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client traced
  simp only [simulateQ_bind, StateT.run_bind]
  have prep := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected) []
  rw [prep, bind_map_left]
  rw [map_bind]
  apply bind_congr
  intro prepared
  simp only [PqxdhCorrelatedExpand.rootCoins, OracleComp.liftComp_pure,
    simulateQ_pure, StateT.run_pure, pure_bind, simulateQ_map, StateT.run_map, cold, labels]
  have logged := RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.program_log setup checks ambient selected.val
    prepared.pairs prepared.publicKey prepared.challenge selectedAccept template (cold native)
  simp only [cold, labels, List.filterMap_nil] at logged
  rw [logged]
  simp [Functor.map_map]

/-- Every supported retained Word history has no more family occurrences than the original callback cap. -/
theorem traced_bound (cap : Nat)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap)
    (result : Bool × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support (traced setup checks ambient count selected selectedAccept native template)) :
    (labels result.2.2.2).length ≤ cap := by
  have reached : (result.1, labels result.2.2.2) ∈ support
      ((simulateQ handler (RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient count selected selectedAccept native template)).run []) := by
    rw [source_log, support_map]
    exact ⟨result, supported, rfl⟩
  have capBound := RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots
    setup checks ambient count selected selectedAccept native template cap bounded
  simpa using RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound _ _ capBound [] _ reached

#guard_full_output_values traced_bound includes [source_log, RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots, RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound]
#guard_full_output_values source_log includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.program_log,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.traced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.traced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.source_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.source_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.traced_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog.traced_bound
