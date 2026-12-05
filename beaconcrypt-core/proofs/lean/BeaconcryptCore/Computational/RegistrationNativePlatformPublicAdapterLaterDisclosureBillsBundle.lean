-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBundleSource
/-! The literal source Init bundle keeps its one transcript digest after the actual World quiet interpreter, source KEM routing, stateful platform writer and owner/environment reconstruction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual bundle interpretation counts its trusted World hash tag only; every platform writer callback forwards only source coins. -/
theorem bundle_step_hash (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore
      (mlSource := source) setup checks representation created selected pairs publicKey challenge writer query)
      (if BundleHash (E := E) (KemSK := KemSK) query then 1 else 0) := by
  cases query with
  | inl query => exact trusted_core_hash setup checks representation created selected pairs publicKey challenge query
  | inr query =>
    intro before
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore, StateT.run,
      isQueryBoundP_map_iff]
    exact coins_hash _

/-- Every proved generic source bundle hash allowance survives the actual trusted and writer interpreter on every source reply. -/
theorem bundle_program_hash {X : Type}
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) X) (cap : Nat)
    (bounded : work.IsQueryBoundP (BundleHash (E := E) (KemSK := KemSK)) cap) :
    HashBound (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore
      (mlSource := source) setup checks representation created selected pairs publicKey challenge writer) work) cap := by
  intro before
  exact bounded.simulateQ_run_of_step
    (fun query counted current => by
      simpa only [counted, ite_true] using
        bundle_step_hash setup checks representation created selected pairs publicKey challenge writer query current)
    (fun query uncounted current => by
      simpa only [uncounted, ite_false] using
        bundle_step_hash setup checks representation created selected pairs publicKey challenge writer query current) before

/-- The actual quiet bundle block has one shared hash, independent of its pure SDK reply conversion and every incoming owner, journal and platform state. -/
theorem bundle_core_hash {Y : Type} (index : Nat) (finish : RustM (Option (alloc.vec.Vec U8)) → Y) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore
        setup checks representation created selected pairs publicKey challenge writer)
      (RegistrationNativePlatformGenericBundle.program (n := n) E setup source index) finish) 1 := by
  intro before
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock,
    StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  exact bundle_program_hash setup checks representation created selected pairs publicKey challenge writer _ 1
    (bundle_source_hash setup index _ _) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_step_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_step_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_program_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_program_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_core_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_core_hash
