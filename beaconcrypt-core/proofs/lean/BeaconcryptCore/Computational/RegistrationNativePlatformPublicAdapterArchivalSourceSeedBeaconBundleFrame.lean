-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram
/-! The actual platform Bundle, with arbitrary dynamic allocator/serializer and all error outcomes, preserves auxiliary seeds and used-role flags. Its no-hidden-install property is derived from the literal complete source program. Every original native and platform poststate is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame (nativeFields)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet (Bad)
variable {n : Nat} {I E KemSK Reader Response Value Platform : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The genuine shared native provider retains both fields under the caller's actual platform coin effects. -/
theorem trusted (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : ¬RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Hidden (KemSK := KemSK) query)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : ((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.trusted coins setup checks representation created source query).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before := by
  apply RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted setup checks codec route
    representation created query allowed before outcome.1
  apply OracleComp.support_simulateQ_run'_subset coins _ previous
  rw [StateT.run'_eq, support_map]
  exact ⟨outcome, supported, rfl⟩

/-- Effectful writer calls retain the complete native state, including both fields, on every writer reply. -/
theorem handler (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) (allowed : ¬Bad (E := E) (KemSK := KemSK) query)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.bundleHandler coins setup checks representation created source writer query).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before := by
  cases query with
  | inl query => exact trusted coins setup checks codec route representation created query allowed before previous outcome supported
  | inr query =>
    simp only [RegistrationNativePlatformExperiment.bundleHandler, RegistrationNativePlatformExperiment.writer,
      StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
    obtain ⟨result, _written, same⟩ := supported
    cases same
    rfl

/-- Every adaptive continuation of this actual source writer/native dictionary preserves both fields. -/
theorem program (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value)
    (quiet : work.AllQueriesSatisfy (fun query => ¬Bad (E := E) (KemSK := KemSK) query))
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : (Value × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((simulateQ
      (RegistrationNativePlatformExperiment.bundleHandler coins setup checks representation created source writer) work).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    obtain ⟨allowed, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, stepped, continued⟩ := supported
    have first := handler coins setup checks codec route representation created writer query allowed before previous middle stepped
    exact (ih middle.1.1 (later middle.1.1) middle.1.2 middle.2 continued).trans first

/-- The complete actual platform Bundle derives its seed/use frame internally, with no supplied source-query or writer-success premise. -/
theorem bundle (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (source : RegistrationNativeMldsa.Source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp)) (index : Nat)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : (RustM (Option Pqxdh.Bytes) × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.bundle coins setup checks representation created source writer index).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before := by
  change outcome ∈ support ((RegistrationNativePlatformExperiment.bundle coins setup checks representation created source writer index before).run previous) at supported
  simp only [RegistrationNativePlatformExperiment.bundle, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨result, stepped, same⟩ := supported
  cases same
  exact program coins setup checks codec route representation created writer _ (by
    apply (isQueryBoundP_zero_iff _ (fun query => ¬Bad (E := E) (KemSK := KemSK) query)).mp
    exact (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram.program setup index
      before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)).of_imp
        (fun query doubled => Classical.not_not.mp doubled)) before previous result stepped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.trusted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.trusted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.handler
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.bundle
