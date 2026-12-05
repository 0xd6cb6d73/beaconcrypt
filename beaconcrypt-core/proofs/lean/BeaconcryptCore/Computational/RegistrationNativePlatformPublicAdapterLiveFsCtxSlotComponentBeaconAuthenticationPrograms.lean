-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconAuthentication

/-! Adaptive authentication retains the full changing local owners, environment, observations, Word and CTX state. Each actual callback supplies its own source and supported-prefix law, so no whole-program certificate or final-state promise is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem authentication_program_bind_run {B : Type}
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

/-- Every adaptive authentication program preserves the actual full prefix and detached marker locality by its concrete per-query laws. -/
theorem authentication_program_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((simulateQ (authentication setup) work).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  induction work using OracleComp.inductionOn generalizing owners environment before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [authentication_program_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have nextInv := authentication_query_prefix setup decode ctxCrypto key crypto world stop direction ordinal
        query owners environment before ctx held localMarkers head reached
      exact ih head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2 nextInv.1 nextInv.2 result continued

private abbrev NativeAuthenticationState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectAuthentication (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativeAuthenticationState n source P KemSK A :=
  (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Adaptive authentication restores the complete native marginal using the same supported head at every bind; full combined-prefix preservation is separate. -/
theorem authentication_program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((simulateQ (authentication setup) work).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((simulateQ (nativeAuthentication setup) work).run owners).run (projectEnv key ctx.2.cache environment)).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  induction work using OracleComp.inductionOn generalizing owners environment before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [authentication_program_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((authentication setup query).run owners).run environment).run before))).run ctx
      let next : NativeAuthenticationState n source P KemSK (RegistrationAuthenticationExecutor.Spec.Range query) →
          ProbComp (NativeAuthenticationState n source P KemSK A) := fun actual =>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((simulateQ (nativeAuthentication setup) (continuation actual.1.1.1)).run actual.1.1.2).run actual.1.2).run actual.2)
      have headSource : projectAuthentication key <$> head = _ :=
        authentication_query_source setup decode ctxCrypto key crypto world stop direction ordinal
          query owners environment before ctx held localMarkers
      calc
        _ = (projectAuthentication key <$> head) >>= next := by
          rw [bind_map_left]
          apply OracleComp.bind_congr_of_forall_mem_support
          intro actual supported
          have reached := authentication_query_prefix setup decode ctxCrypto key crypto world stop direction ordinal
            query owners environment before ctx held localMarkers actual supported
          exact ih actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2 reached.1 reached.2
        _ = _ := by
          rw [headSource]
          simp only [next, StateT.run_bind, simulateQ_bind]

private theorem observed_frontend_bind {B : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (next : A → RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State B)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (quietNext : ∀ value, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (next value))
    (quietAll : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (work >>= next)) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH (P := P) (work >>= next) quietAll =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH work quiet >>= fun value =>
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH (next value) (quietNext value)) := by
  funext owners environment
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH, StateT.run_bind]
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_frontend_bind _ _ (quiet owners environment)
    (fun result => quietNext result.1.1 result.1.2 result.2)]
  simp only [simulateQ_bind]
  rfl

private theorem observed_frontend_simulate {J : Type} (spec : OracleSpec J)
    (handler : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State))
    (quiet : ∀ query, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (handler query))
    (work : OracleComp spec A)
    (quietAll : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (simulateQ handler work)) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH (P := P) (simulateQ handler work) quietAll =
      simulateQ (fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
        (handler query) (quiet query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query continuation ih =>
      have unfolded : simulateQ handler (liftM (spec.query query) >>= continuation) =
          (handler query >>= fun reply => simulateQ handler (continuation reply)) := by
        rw [simulateQ_bind, simulateQ_spec_query]
      generalize actual : simulateQ handler (liftM (spec.query query) >>= continuation) = action at quietAll ⊢
      rw [actual] at unfolded
      cases unfolded
      rw [observed_frontend_bind _ _ (quiet query)
        (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet spec handler quiet (continuation reply))]
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun reply => ih reply _

/-- Original observed authentication is exactly the adaptive simulation of its literal observed callbacks; its actual World-only certificate is derived internally. -/
theorem authentication_native_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH (n := n) (P := P)
      (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet
        RegistrationAuthenticationExecutor.Spec _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup) work) =
      simulateQ (nativeAuthentication setup) work := by
  exact observed_frontend_simulate RegistrationAuthenticationExecutor.Spec
    (RegistrationNativeBeaconFrontend.authentication setup source)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup) work _

/-- The complete original observed authentication program is recovered from actual supported prefixes; no caller syntax or body-source certificate is needed. -/
theorem authentication_original_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((simulateQ (authentication setup) work).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
          (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet
            RegistrationAuthenticationExecutor.Spec _
              (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup) work)).run owners).run
                (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rw [authentication_native_program]
  exact authentication_program_source setup decode ctxCrypto key crypto world stop direction ordinal
    work owners environment before ctx held localMarkers

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_native_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_original_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix,
  OracleComp.mem_support_bind_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_source includes [
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_native_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_native_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_frontend_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_original_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_native_program]
