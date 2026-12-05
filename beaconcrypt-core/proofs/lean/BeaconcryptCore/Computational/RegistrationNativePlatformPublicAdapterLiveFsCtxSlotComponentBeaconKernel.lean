-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconCoins

/-! The actual Beacon agreement primitive uses the saved owner's classical operands and original early KEM provider. Its classical coins retain their genuine charge and current mask, while provider coins keep their original uncounted path. Every reply, reached provider state, Native/history field and CTX coordinate remains in the same computation. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The saved actual owner supplies classical operands; KEM queries retain the literal original early provider and ordinary absent-word reply. -/
noncomputable def beaconKernel :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) (ServiceM n source P KemSK)
  | .inl (.inl query) => simulateQ beaconCoins (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
  | .inl (.inr query) => routedKem setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- Each actual Beacon primitive restores the complete original reached Word and unchanged CTX from the local incoming prefix, without a caller body or provider law. -/
theorem beacon_kernel_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH
            setup selected pairs publicKey challenge exposed owner oneTime query).run
              (projectState key ctx.2.cache before)) := by
  rcases query with (query | query) | query
  · exact beacon_coins_program_source decode ctxCrypto key crypto world stop direction ordinal
      (Prod.fst <$> (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩) before ctx held
  · exact routed_kem_source setup selected pairs publicKey challenge exposed (.inr query)
      decode ctxCrypto key crypto world stop direction ordinal before ctx
  · rfl

private theorem provider_actual_frame {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((provider work).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  rw [provider_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

private theorem routed_actual_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : ((RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((routedKem setup selected pairs publicKey challenge exposed query).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  rcases query with query | (query | query)
  · exact provider_actual_frame decode ctxCrypto key crypto world stop direction ordinal _ before ctx result supported
  · exact provider_actual_frame decode ctxCrypto key crypto world stop direction ordinal _ before ctx result supported
  · cases exposed <;> exact provider_actual_frame decode ctxCrypto key crypto world stop direction ordinal _ before ctx result supported

/-- Every actual primitive result internally preserves the complete prefix, CTX and current ROM cut, retaining optional KEM poststates and the original classical coin charges. -/
theorem beacon_kernel_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 ∧ result.2 = ctx ∧
      result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  rcases query with (query | query) | query
  · exact beacon_coins_program_prefix decode ctxCrypto key crypto world stop direction ordinal
      (Prod.fst <$> (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩) before ctx held result supported
  · have post := routed_kem_prefix setup selected pairs publicKey challenge exposed (.inr query)
      decode ctxCrypto key crypto world stop direction ordinal before ctx held result supported
    have frame := routed_actual_frame setup selected pairs publicKey challenge exposed
      decode ctxCrypto key crypto world stop direction ordinal (.inr query) before ctx result supported
    exact ⟨post, frame.1, frame.2⟩
  · simp only [beaconKernel, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨held, rfl, rfl⟩

private theorem kernel_bind_run {A B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (next : A → ServiceM n source P KemSK B)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Every adaptive saved-owner Beacon primitive program restores the complete original Word and unchanged CTX using the same supported head at each continuation. -/
theorem beacon_kernel_program_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime) work).run
            (projectState key ctx.2.cache before)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [kernel_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (((beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) query).run before))).run ctx
      let next : (((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
          ProbComp ((A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime)
              (continuation actual.1.1)).run actual.1.2)
      have headSource := beacon_kernel_source setup selected pairs publicKey challenge exposed owner oneTime decode ctxCrypto key crypto world stop direction ordinal query before ctx held
      calc
        _ = ((fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          exact ih result.1.1 result.1.2 result.2
            (beacon_kernel_prefix setup selected pairs publicKey challenge exposed owner oneTime decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported).1
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Every adaptive saved-owner Beacon primitive program internally preserves the complete prefix, CTX and current ROM cut at the same supported run. -/
theorem beacon_kernel_program_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 ∧ result.2 = ctx ∧
      result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact ⟨held, rfl, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [kernel_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have nextInv := beacon_kernel_prefix setup selected pairs publicKey challenge exposed owner oneTime decode ctxCrypto key crypto world stop direction ordinal
        query before ctx held head reached
      have tail := ih head.1.1 head.1.2 head.2 nextInv.1 result continued
      exact ⟨tail.1, tail.2.1.trans nextInv.2.1, tail.2.2.trans nextInv.2.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel includes [
  BeaconcryptCore.Computational.RegistrationNativeKemBackend.beaconOther,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootProgram,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_prefix]
