-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeFrontendBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformServerHashBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills
/-! Concrete execution fees for the current restricted Build source. Its real shared hash is paid explicitly; no related-material sampling service is invoked. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformEffectCompiler (Spec)
open RegistrationNativePlatformNativeBuildBills (effectCost)
variable {n : Nat} {Value : Type}
/-- One literal uniform draw,64 per shared hash or possible seed installation, and one per external sampler query. -/
noncomputable def fee (query : (Spec n).Domain) : Nat :=
  effectCost .coin query + 64 * effectCost .hash query + 64 * effectCost .administrative query +
    if RegistrationNativePlatformPublicExternalBuild.IsExternal query then 1 else 0
private theorem seed_le (reference : PqxdhRecordLiftInterface.KernelRef n) :
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost reference ≤ 64 := by
  cases reference <;> simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost]
private theorem effect_le (query : (EnvEffects n).Domain) :
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query ≤ fee (.inl query) := by
  cases query with
  | inl coin => simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      fee, effectCost, RegistrationNativePlatformPublicExternalBuild.IsExternal, PqxdhRecordLiftInterface.effectKind]
  | inr capability =>
    cases capability <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost, fee,
      effectCost, RegistrationNativePlatformPublicExternalBuild.IsExternal, PqxdhRecordLiftInterface.effectKind,
      reduceCtorEq, ite_false, ite_true, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]
    all_goals first | exact seed_le _ | omega
/-- The actual private World interpreter retains every cache/state effect and pays its individual source fee. -/
theorem query_draws (query : (Spec n).Domain) (before : PqxdhRecordLiftWorld.State n) :
    ((RegistrationNativePlatformWorldEffectView.implementation query).run before).IsTotalQueryBound (fee query) := by
  cases query with
  | inl effect =>
    simpa only [RegistrationNativePlatformWorldEffectView.implementation,
      RegistrationNativePlatformWorldEffectClosure.implementation, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff] using
        (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws effect before).mono (effect_le effect)
  | inr coin =>
    simp [RegistrationNativePlatformWorldEffectView.implementation,
      RegistrationNativePlatformWorldEffectClosure.implementation, StateT.run, StateT.lift,
      fee, effectCost, RegistrationNativePlatformPublicExternalBuild.IsExternal, IsTotalQueryBound,
      isQueryBound_query_iff]
/-- Adaptive execution of the literal restricted source tree preserves its internally derived weighted sampler fee. -/
theorem program_draws (work : OracleComp (Spec n) Value) (cap : Nat)
    (bounded : PqxdhRecordLiftCtxProgramBounds.Weighted fee work cap) (before : PqxdhRecordLiftWorld.State n) :
    ((simulateQ RegistrationNativePlatformWorldEffectView.implementation work).run before).IsTotalQueryBound cap := by
  exact PqxdhRecordLiftCtxProgramBounds.weighted_run fee (fun _ => 1)
    RegistrationNativePlatformWorldEffectView.implementation work cap before bounded query_draws
/-- Separate actual coin/hash/install/external ledgers combine before their current World execution. -/
theorem source_budget (work : OracleComp (Spec n) Value) (coins hashes installs external : Nat)
    (coinBound : PqxdhRecordLiftCtxProgramBounds.Weighted (effectCost .coin) work coins)
    (hashBound : PqxdhRecordLiftCtxProgramBounds.Weighted (effectCost .hash) work hashes)
    (installBound : PqxdhRecordLiftCtxProgramBounds.Weighted (effectCost .administrative) work installs)
    (externalBound : work.IsQueryBoundP RegistrationNativePlatformPublicExternalBuild.IsExternal external) :
    PqxdhRecordLiftCtxProgramBounds.Weighted fee work (coins + 64 * hashes + 64 * installs + external) := by
  have first := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ coinBound
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ work hashes hashBound)
  have second := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ first
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ work installs installBound)
  change PqxdhRecordLiftCtxProgramBounds.Weighted
    (fun query => effectCost .coin query + 64 * effectCost .hash query + 64 * effectCost .administrative query +
      if RegistrationNativePlatformPublicExternalBuild.IsExternal query then 1 else 0) work _
  simpa only [Nat.one_mul] using PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ second
    (PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 1 work external externalBound)
section Branch
open BeaconcryptCore.Refinement
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign byteCap packetCap : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (bytesBound : ∀ amount state, ((reserveBytes amount).run state).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount state, ((reservePackets amount).run state).IsTotalQueryBound packetCap)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include signing bytesBound packetsBound
/-- Actual first-record/publication/install branches derive all source ledgers from the existing individual signer and capacity contracts. -/
theorem branch_fee (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (choice : RegistrationNativePairedChoice.Choice n)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    PqxdhRecordLiftCtxProgramBounds.Weighted fee
      ((RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial choice).run before)
      (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) := by
  have coins := RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased .coin control initial choice before
  have hashes := RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased .hash control initial choice before
  have installs := RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased .administrative control initial choice before
  have external := RegistrationNativePlatformPublicExternalFrontend.branch_bound source view failure reserveBytes reservePackets byteCap packetCap bytesBound packetsBound sign erased control initial choice before
  have bill := source_budget _ _ _ _ _ coins hashes installs external
  simpa [RegistrationNativePlatformNativeFrontendBills.branchCost,
    RegistrationNativePlatformNativeFrontendBills.publicationCost, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativePrimitiveCosts.coinCost, RegistrationNativeBuildCosts.adminCost,
    Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bill
/-- The actual shared-World execution of each concrete Build body retains its complete source sampler allowance. -/
theorem branch_draws (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (choice : RegistrationNativePairedChoice.Choice n)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (world : PqxdhRecordLiftWorld.State n) :
    (((RegistrationNativePlatformWorldEffectView.close
      (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial choice)).run world).run before).IsTotalQueryBound
      (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) := by
  simpa only [RegistrationNativePlatformWorldEffectView.close, StateT.run,
    IsTotalQueryBound, isQueryBound_map_iff] using
      program_draws _ _ (branch_fee source view failure reserveBytes reservePackets sign qSign byteCap packetCap
        signing bytesBound packetsBound erased control initial choice before) world
open PqxdhServerAuthExperiment (Setup Codec)
variable {I KemSK Reader Response : Type} {base : OracleSpec I}
/-- The same literal native first-record/publication/install body has the derived allowance; source equality is proved upstream, never supplied by the caller. -/
theorem native_branch_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (choice : RegistrationNativePairedChoice.PrivateChoice n)
    (before : RegistrationServerRootCompiler.Local n) (previous : P) :
    (((RegistrationNativePlatformPairedServerService.privateBranch
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
      (RegistrationNativePlatformSourceBuild.write helper)
      (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins sign)
      (RegistrationNativePlatformSourceBuild.encode writer)
      (RegistrationNativePlatformPairedServerService.nativeEffects RegistrationNativePlatformMldsaProgram.coins)
      control initial choice).run before).run previous).IsTotalQueryBound
      (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) := by
  have same := RegistrationNativePlatformServerRestrictedService.source_branch setup codec view failure allocation erased helper sign writer control initial choice before previous
  have bill := branch_draws setup.source view failure reserveBytes reservePackets sign qSign byteCap packetCap
    signing bytesBound packetsBound erased control initial (RegistrationNativePairedChoice.publicChoice choice)
    (before.world.2, previous) (RegistrationNativeWorldView.project before.world.1)
  have budgets := congrArg (fun program => program.IsTotalQueryBound (3 * qSign + 320 + (4 * byteCap + 3 * packetCap))) same
  simp only [IsTotalQueryBound, isQueryBound_map_iff] at budgets
  exact Eq.mpr budgets bill
end Branch
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.fee

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.query_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.query_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.program_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.source_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.source_budget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_fee

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.native_branch_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.native_branch_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.query_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.effect_le]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.query_draws,
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.source_budget includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_add,
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_indicator,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformNativeFrontendBills.branch_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalFrontend.branch_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.source_budget]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_fee,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.program_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.native_branch_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformServerRestrictedService.source_branch,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.branch_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformWorldEffectView.implementation includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformWorldEffectClosure.implementation,
  BeaconcryptCore.Computational.RegistrationNativeWorldView.project]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformWorldEffectClosure.implementation includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService.privateBranch includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService.knownStage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService.hiddenStage]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService.knownStage includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformBoundPublication.program,
  BeaconcryptCore.Computational.RegistrationNativePairedServerService.knownAfter]
