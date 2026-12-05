-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconDriver

/-! Every adaptive Beacon root/ordinary driver program supplies its concrete query source and actual supported-prefix facts internally. The same reached owners, environment, observations, complete Word and CTX state are threaded through each continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

private theorem driver_program_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : InitialOpening.BeaconM n source P KemSK A)
    (next : A → InitialOpening.BeaconM n source P KemSK B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((work >>= next).run owners).run environment).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              (((work.run owners).run environment).run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((((next result.1.1.1.1).run result.1.1.1.2).run result.1.1.2).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Every adaptive actual root/ordinary driver program preserves the actual full prefix and detached marker locality by its concrete per-query laws. -/
theorem beacon_driver_program_prefix (rootIndex : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  induction work using OracleComp.inductionOn generalizing owners environment before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [driver_program_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have nextInv := beacon_driver_prefix setup selected pairs publicKey challenge exposed owner oneTime decode ctxCrypto key crypto world stop direction ordinal
        rootIndex query owners environment before ctx held localMarkers head reached
      exact ih head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2 nextInv.1 nextInv.2 result continued

private abbrev NativeDriverResult (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectDriver (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativeDriverResult n source P KemSK A :=
  (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Adaptive actual root/ordinary agreement restores both local layers, observations, full native Word and unchanged CTX through the same supported head at every continuation. -/
theorem beacon_driver_program_source (rootIndex : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (projectDriver key result, result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
            work).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH
            setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  induction work using OracleComp.inductionOn generalizing owners environment before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [driver_program_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run
            owners).run environment).run before))).run ctx
      let next : (NativeDriverResult n source P KemSK
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
          ProbComp (NativeDriverResult n source P KemSK A × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH
              setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
                (continuation actual.1.1.1.1)).run actual.1.1.1.2).run actual.1.1.2).run actual.1.2)
      have headSource : (fun result => (projectDriver key result, result.2)) <$> head = _ :=
        beacon_driver_source setup selected pairs publicKey challenge exposed owner oneTime
          decode ctxCrypto key crypto world stop direction ordinal rootIndex query owners environment before ctx held
      calc
        _ = ((fun result => (projectDriver key result, result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          have post := beacon_driver_prefix setup selected pairs publicKey challenge exposed owner oneTime
            decode ctxCrypto key crypto world stop direction ordinal rootIndex query owners environment before ctx
            held localMarkers result supported
          exact ih result.1.1.1.1 result.1.1.1.2 result.1.1.2 result.1.2 result.2 post.1 post.2
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Actual Beacon agreement runs its original identity/binding admission and bounded root-reference driver under the saved owner's literal callbacks. -/
noncomputable def agreement (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse) :
    InitialOpening.BeaconM n source P KemSK (RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome) :=
  simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)

/-- Actual admitted, rejected, failed and divergent entry paths retain the complete original driver computation and unchanged CTX, without an admission or successful-root premise. -/
theorem agreement_source (rootIndex : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (projectDriver key result, result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((agreement setup selected pairs publicKey challenge exposed owner oneTime rootIndex
            authenticated).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH
            setup selected pairs publicKey challenge exposed owner oneTime rootIndex)
              (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run
                (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) :=
  beacon_driver_program_source setup selected pairs publicKey challenge exposed owner oneTime rootIndex
    decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    owners environment before ctx held localMarkers

/-- Every supported actual identity/binding admission and driver result internally supplies the full reached prefix and detached marker locality. -/
theorem agreement_prefix (rootIndex : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : ((((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome) ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((agreement setup selected pairs publicKey challenge exposed owner oneTime rootIndex
          authenticated).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests :=
  beacon_driver_program_prefix setup selected pairs publicKey challenge exposed owner oneTime rootIndex
    decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    owners environment before ctx held localMarkers result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix,
  OracleComp.mem_support_bind_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon]
