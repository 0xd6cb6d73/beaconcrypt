-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureContinuation
/-! Actual authentication, agreement and opening preserve the current indexed physical owner address while their phase, history and environment may change. Local same-result frames are derived from the concrete callbacks, not supplied by a final caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual three local state layers thread one complete reached result through bind. -/
theorem beacon_bind_run {A B : Type} (work : InitialOpening.BeaconM n source P KemSK A)
    (next : A → InitialOpening.BeaconM n source P KemSK B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    ((((work >>= next).run owners).run environment).run before) =
      (do let result ← (((work.run owners).run environment).run before)
          ((((next result.1.1.1).run result.1.1.2).run result.1.2).run result.2)) := rfl

/-- A local exact callback owner frame threads through the same supported free program and its changing environment/Word state. -/
theorem beacon_program_owners {I A : Type} {spec : OracleSpec I}
    (handler : QueryImpl spec (InitialOpening.BeaconM n source P KemSK))
    (leaf : ∀ query owners environment before result,
      result ∈ support ((((handler query).run owners).run environment).run before) → result.1.1.2 = owners)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ handler work).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  revert owners environment before result supported
  induction work using OracleComp.inductionOn with
  | pure value =>
    intro owners environment before result supported
    simp only [simulateQ_pure, StateT.run_pure] at supported
    have same : result = (((value, owners), environment), before) := by simpa using supported
    cases same
    rfl
  | query_bind query next ih =>
    intro owners environment before result supported
    have query_run : simulateQ handler (liftM (spec.query query) : OracleComp spec (spec query)) = handler query := by
      change id <$> handler query = handler query
      rw [id_map]
    rw [simulateQ_bind, beacon_bind_run, query_run] at supported
    obtain ⟨step, step_supported, remaining⟩ := mem_support_bind_peel _ _ supported
    exact (ih step.1.1.1 step.1.1.2 step.1.2 step.2 result remaining).trans
      (leaf query owners environment before step step_supported)

/-- A concrete local wrapper keeps detached owners around one arbitrary full reached Word result. -/
theorem detached_map_owners {A B : Type} (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (observations : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (work : OracleComp ServiceSpec (A × State n source P KemSK)) (post : A → B)
    (result : ((B × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((fun actual => (((post actual.1, owners), environment),
      (observations, actual.2))) <$> work)) : result.1.1.2 = owners := by
  obtain ⟨actual, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl

/-- A pure local result keeps the actual supplied owners without inspecting its reply carrier. -/
theorem detached_pure_owners {A : Type} (reply : A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (pure (((reply, owners), environment), before) : OracleComp ServiceSpec _)) :
    result.1.1.2 = owners := by
  have same : result = (((reply, owners), environment), before) := by simpa using supported
  cases same
  rfl

/-- Actual authentication callbacks preserve detached owners in every original hash/signature branch. -/
theorem authentication_query_owners {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationAuthenticationExecutor.Spec query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((authentication setup query).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  cases query with
  | hash request =>
    exact detached_map_owners owners environment before.1
      ((World.maskedQueries (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))).run before.2)
      (fun digest => core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) result supported
  | mldsa request =>
    exact detached_pure_owners (RegistrationAuthenticationShared.verifyMldsa source.verify request)
      owners environment before result supported
  | ed25519 request =>
    exact detached_pure_owners (RegistrationAuthenticationShared.verifyEd25519 setup.source.crypto request)
      owners environment before result supported

/-- Every actual authentication program keeps that same detached owner list without an external frame condition. -/
theorem authentication_program_owners {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ (authentication setup) work).run owners).run environment).run before)) :
    result.1.1.2 = owners :=
  beacon_program_owners (authentication setup) (authentication_query_owners setup) work owners environment before result supported

/-- Arbitrary observed Word work retains the same detached owner list through the actual base lens. -/
theorem beacon_base_owners {A : Type}
    (work : StateT (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      State n source P KemSK) (OracleComp ServiceSpec) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((beaconBase work).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  change result ∈ support ((fun actual => (((actual.1, owners), environment), actual.2)) <$> work.run before) at supported
  obtain ⟨actual, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl

/-- Root and ordinary agreement callbacks preserve the actual current owners while retaining their changing request journal. -/
theorem driver_query_owners {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex query).run
      owners).run environment).run before)) : result.1.1.2 = owners := by
  cases query with
  | inl query =>
    exact beacon_base_owners _ owners environment before result supported
  | inr query =>
    simp only [beaconDriver, beaconOld, beacon_bind_run, agreementJournal, StateT.run_lift] at supported
    exact beacon_base_owners _ owners _ before result supported

/-- Every actual agreement driver program preserves current detached owners without assuming an environment frame. -/
theorem driver_program_owners {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ
      (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex) work).run owners).run environment).run before)) :
    result.1.1.2 = owners :=
  beacon_program_owners _ (driver_query_owners setup selected pairs publicKey challenge exposed saved oneTime rootIndex)
    work owners environment before result supported

/-- The actual generic first-opening result, retaining every Rust/refusal/completion alternative. -/
abbrev FinishOpened := RustM (core.result.Result
  (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)

/-- The actual payload suffix retains owners while appending its original local marker metadata. -/
theorem payload_suffix_owners
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (send receive next : ChainH)
    (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((FinishOpened × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((InitialOpening.payloadSuffix ready send receive next material context).run
      owners).run environment).run before)) : result.1.1.2 = owners :=
  detached_map_owners owners (InitialOpening.afterPayloadEnv environment material 1#u64 context) before.1
    ((InitialOpening.payloadMaskedWord material 1#u64 ready.applicationCiphertext context).run before.2)
    (fun reply => InitialOpening.completed (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) reply) result supported

/-- The real root lookup and one supported first-chain step preserve the same detached owner list. -/
theorem cell_opening_owners (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((FinishOpened × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((InitialOpening.cellOpening kdf ready context).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  cases chains : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none =>
    apply detached_pure_owners (.div : FinishOpened) owners environment before result
    simpa only [InitialOpening.cellOpening, StateT.run, chains] using supported
  | some pair =>
    rcases pair with ⟨first, second⟩
    simp only [InitialOpening.cellOpening, StateT.run, chains] at supported
    obtain ⟨derived, _, remaining⟩ := mem_support_bind_peel _ _ supported
    exact payload_suffix_owners ready second first derived.1 derived.2 context owners environment before result remaining

/-- Every actual parser/KDF/opening outcome preserves owners and keeps its actual changing environment and full reached Word state. -/
theorem initial_opening_owners (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((FinishOpened × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  simp only [InitialOpening.initialOpening, StateT.run] at supported
  split at supported
  · exact detached_pure_owners _ owners _ before result supported
  · exact detached_pure_owners _ owners _ before result supported
  · exact detached_pure_owners _ owners _ before result supported
  · exact cell_opening_owners kdf ready _ owners _ before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_bind_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_bind_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_program_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_program_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_map_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_map_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_pure_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_pure_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_query_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_query_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_program_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_program_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_base_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_base_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_query_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_query_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_program_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_program_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FinishOpened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FinishOpened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_suffix_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_suffix_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.cell_opening_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.cell_opening_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_owners

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_program_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_program_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_query_owners]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_program_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_program_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.driver_query_owners]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.cell_opening_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_pure_owners]
