-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame
/-! Whole actual Beacon source programs preserve the auxiliary seeds and used-role flags. Controller-specific certificates come from literal source bodies; the original native provider, caller-platform coin effects and all failure/rollback paths remain. These operational frames do not assert entropy of any retained state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame (nativeFields)
variable {n : Nat} {I KemSK Reader Response Value Platform : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- All adaptive trusted callback continuations preserve the exact two source bookkeeping fields. -/
theorem program (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (quiet : work.AllQueriesSatisfy (fun query => ¬Hidden (KemSK := KemSK) query))
    (before : RegistrationNativeExperiment.State n KemSK source)
    (outcome : Value × RegistrationNativeExperiment.State n KemSK source)
    (supported : outcome ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)) :
    nativeFields outcome.2 = nativeFields before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    obtain ⟨allowed, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, stepped, continued⟩ := supported
    have first := RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted setup checks codec route
      representation created query allowed before middle stepped
    exact (ih middle.1 (later middle.1) middle.2 continued).trans first

/-- The actual owner/environment wrapper changes no seed or used-role field when it restores its exact source logs. -/
theorem beacon (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : Quiet work) (before : RegistrationNativeExperiment.State n KemSK source)
    (outcome : Value × RegistrationNativeExperiment.State n KemSK source)
    (supported : outcome ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created work).run before)) :
    nativeFields outcome.2 = nativeFields before := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨result, stepped, same⟩ := supported
  cases same
  exact program setup checks codec route representation created _
    (by
      apply (isQueryBoundP_zero_iff _ (fun query => ¬Hidden (KemSK := KemSK) query)).mp
      exact (quiet before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)).of_imp
        (fun query doubled => Classical.not_not.mp doubled))
    before result stepped

/-- Source coin interpretation can retain arbitrary caller-platform effects without introducing a hidden seed installation. -/
theorem platform (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : Quiet work) (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : (Value × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation created work)).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before := by
  apply beacon setup checks codec route representation created work quiet before outcome.1
  apply OracleComp.support_simulateQ_run'_subset coins _ previous
  rw [StateT.run'_eq, support_map]
  exact ⟨outcome, supported, rfl⟩

/-- Actual physical Create has the frame on every returned outcome and original platform coin trace. -/
theorem create (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : (RustM (Option Nat) × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation created
        (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before :=
  platform coins setup checks codec route representation created _ (create_quiet setup edPin mlPin keyId) before previous outcome supported

/-- The ordinary native Bundle has the same exact seed/use frame through every publication failure. -/
theorem bundle (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (outcome : RustM (Option Pqxdh.Bytes) × RegistrationNativeExperiment.State n KemSK source)
    (supported : outcome ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created
      (RegistrationNativeBeaconFrontend.bundle setup source wire index)).run before)) :
    nativeFields outcome.2 = nativeFields before :=
  beacon setup checks codec route representation created _ (bundle_quiet setup wire index) before outcome supported

/-- Actual physical Finish installs only the known source kernel, including every copy, authentication, opening and install refusal. -/
theorem finish (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : Platform)
    (outcome : (RustM (Option Pqxdh.Bytes) × RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : outcome ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation created
        (RegistrationNativePlatformBeaconFinish.finish setup source wire index packet))).run before).run previous)) :
    nativeFields outcome.1.2 = nativeFields before :=
  platform coins setup checks codec route representation created _ (finish_quiet setup wire index packet) before previous outcome supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.beacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.platform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.create
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.bundle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.finish
