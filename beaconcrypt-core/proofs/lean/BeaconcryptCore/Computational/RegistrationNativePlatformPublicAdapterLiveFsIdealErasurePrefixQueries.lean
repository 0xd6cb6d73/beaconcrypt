-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureNeutral

/-! The concrete preparation and driver prefix supplies its retained-query restriction internally. Literal original coins, hash, provider and root memoization keep their inputs, replies and complete state; no final caller query certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual detached owner/Env/Word query programs supply their own restriction under adaptive sequencing. -/
theorem finish_queries_locals {I A : Type} {spec : OracleSpec I}
    (handler : QueryImpl spec (FinishViewM n source P KemSK))
    (leaf : ∀ query owners environment before,
      (((handler query owners) environment) before).AllQueriesSatisfy RetainedServiceQuery)
    (work : OracleComp spec A) (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : ObservedViewType n source P KemSK) :
    ((((simulateQ handler work).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  revert owners environment before
  induction work using OracleComp.inductionOn with
  | pure value => intro owners environment before; exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      intro owners environment before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact allQueriesSatisfy_bind (leaf query owners environment before)
        (fun actual => ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2)

/-- Original uniform work uses only the literal ambient coin branch, for every complete probabilistic program. -/
theorem finish_coin_queries {A : Type} (work : ProbComp A) :
    (simulateQ ctxQueries (simulateQ Known.coin work)).AllQueriesSatisfy RetainedServiceQuery := by
  rw [← QueryImpl.simulateQ_compose]
  apply finish_queries_simulate
  intro query
  simp only [QueryImpl.compose, Known.coin, ctxQueries, simulateQ_spec_query,
    allQueriesSatisfy_query_iff, RetainedServiceQuery, RetainedKnownQuery]

/-- Every actual directional cell/coin call is a retained prefix request. -/
theorem finish_cell_queries {A : Type} (work : OracleComp (Spec + unifSpec) A) :
    (simulateQ cellQueries work).AllQueriesSatisfy RetainedServiceQuery := by
  apply finish_queries_simulate
  intro query
  cases query with
  | inl cell =>
      change (liftM (ServiceSpec.query (.inl cell)) : OracleComp ServiceSpec _).AllQueriesSatisfy RetainedServiceQuery
      exact (allQueriesSatisfy_query_iff (spec := ServiceSpec) (.inl cell) RetainedServiceQuery).mpr trivial
  | inr coin => exact finish_coin_queries (unifSpec.query coin)

/-- The actual counted and masked coin handler has no selected raw-opening request. -/
theorem finish_erased_coin_queries (query : unifSpec.Domain)
    (before : SlotViewType n source P KemSK) :
    ((erasedBeaconCoins (source := source) query).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedBeaconCoins, erasedPrimitiveWork, sampledPrimitive, StateT.run,
    bind_pure_comp, finish_queries_map_iff] using
    finish_coin_queries ((simulateQ PqxdhRecordLiftWorld.countCoin (unifSpec.query query)).run 0)

/-- The actual charged public hash uses its original ambient hash request and no selected raw opening. -/
theorem finish_erased_hash_queries (bytes : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    ((erasedHashWord (source := source) bytes).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedHashWord, erasedPrimitiveWork, hashPrimitive, StateT.run,
    bind_pure_comp, finish_queries_map_iff]
  simp only [Known.hash, ctxQueries, simulateQ_spec_query, allQueriesSatisfy_query_iff,
    RetainedServiceQuery, RetainedKnownQuery]

/-- The complete original provider work is retained; its only forwarded effects are the original cell/coin calls. -/
theorem finish_erased_provider_queries {A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : SlotViewType n source P KemSK) :
    ((erasedProviderWork (source := source) work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedProviderWork, StateT.run, finish_queries_map_iff] using
    finish_cell_queries (simulateQ forwardCoins (work.run (viewedProvider (source := source) before)))

/-- Every original authentication program supplies the retained-query condition through its actual hash and verification branches. -/
theorem finish_erased_auth_queries {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : ObservedViewType n source P KemSK) :
    ((((simulateQ (erasedFinishAuthentication setup) work).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply finish_queries_locals
  intro query current env state
  cases query with
  | hash request =>
      simpa only [erasedFinishAuthentication, finish_queries_map_iff] using
        finish_erased_hash_queries (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request) state.2
  | mldsa request => exact allQueriesSatisfy_pure _ _
  | ed25519 request => exact allQueriesSatisfy_pure _ _

/-- Actual complete entering-view preparation supplies its own retained-query restriction in every index/phase/Rust branch. -/
theorem finish_erased_prepare_queries {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners : List (OwnerViewType n source P))
    (environment : Env) (before : ObservedViewType n source P KemSK) :
    ((((erasedFinishPrepare setup index packet).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have rejected {A : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
      (current : List (OwnerViewType n source P)) (env : Env) (state : ObservedViewType n source P KemSK) :
      ((((erasedFinishRejected owner reply).run current).run env).run state).AllQueriesSatisfy RetainedServiceQuery := by
    simp only [erasedFinishRejected, erasedAdvanceWord, erasedAdvanceRaw, StateT.run, map_pure,
      allQueriesSatisfy_pure]
  have choice (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
      (reply : RustM RegistrationResponseExecutor.ResponseResult)
      (current : List (OwnerViewType n source P)) (env : Env) (state : ObservedViewType n source P KemSK) :
      ((((erasedFinishChoice index owner oneTime reply).run current).run env).run state).AllQueriesSatisfy RetainedServiceQuery := by
    cases reply with
    | fail error =>
        simpa only [erasedFinishChoice, StateT.run_map, finish_queries_map_iff] using
          rejected owner (.fail error : RustM (Option Pqxdh.Bytes)) current env state
    | div =>
        simpa only [erasedFinishChoice, StateT.run_map, finish_queries_map_iff] using
          rejected owner (.div : RustM (Option Pqxdh.Bytes)) current env state
    | ok value =>
        cases value with
        | Err error =>
            cases error with
            | Rejected _ =>
                simp only [erasedFinishChoice, StateT.run_map, finish_queries_map_iff]
                exact allQueriesSatisfy_pure _ _
            | Aborted _ =>
                simpa only [erasedFinishChoice, StateT.run_map, finish_queries_map_iff] using
                  rejected owner (.ok none : RustM (Option Pqxdh.Bytes)) current env state
        | Ok authenticated => exact allQueriesSatisfy_pure _ _
  have active (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
      (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
      (current : List (OwnerViewType n source P)) (env : Env) (state : ObservedViewType n source P KemSK) :
      ((((erasedFinishActive setup index owner oneTime pending aborted packet).run current).run env).run state).AllQueriesSatisfy RetainedServiceQuery := by
    unfold erasedFinishActive
    apply allQueriesSatisfy_bind
    · exact finish_erased_auth_queries setup _ _ _ _
    · intro result
      exact choice owner oneTime result.1.1.1 result.1.1.2 result.1.2 result.2
  unfold erasedFinishPrepare
  simp only [StateT.run]
  cases selected : owners[index]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some owner =>
      dsimp only
      cases classification : owner.2.2.2.2.2.2.2.1 with
      | inr completed => simp only [allQueriesSatisfy_pure]
      | inl rawPhase =>
          cases rawPhase with
          | fresh => exact allQueriesSatisfy_pure _ _
          | freshWithCoins oneTime => exact allQueriesSatisfy_pure _ _
          | aborted control => exact allQueriesSatisfy_pure _ _
          | established completed => exact allQueriesSatisfy_pure _ _
          | initSent pending oneTime =>
              dsimp only
              cases pending.aborted_state with
              | fail error => exact allQueriesSatisfy_pure _ _
              | div => exact allQueriesSatisfy_pure _ _
              | ok aborted => exact active _ _ _ _ _ _ _

/-- Every saved-owner primitive program uses only the actual retained coin/provider callbacks. -/
theorem finish_erased_kernel_queries {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : SlotViewType n source P KemSK) :
    ((simulateQ (erasedFinishKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have routed (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
      (state : SlotViewType n source P KemSK) :
      ((erasedFinishRoutedKem setup selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy RetainedServiceQuery := by
    rcases query with query | (query | key)
    · exact finish_erased_provider_queries _ _
    · exact finish_erased_provider_queries _ _
    · cases exposed <;> exact finish_erased_provider_queries _ _
  apply finish_queries_state
  intro query state
  rcases query with (query | query) | query
  · exact finish_queries_state RetainedServiceQuery _ finish_erased_coin_queries _ _
  · exact routed _ _
  · exact allQueriesSatisfy_pure _ _

/-- The actual root memoizer and its saved receipt use only original retained uniform draws. -/
theorem finish_erased_root_queries (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : ObservedViewType n source P KemSK) :
    ((erasedFinishRootProgram (source := source) hmac index query).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have memo (message : PqxdhCorrelatedExtractFamily.Message)
      (cache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
      ((root index message).run cache).AllQueriesSatisfy RetainedServiceQuery := by
    cases found : cache.1 message with
    | some handle => simp only [root, StateT.run, found, allQueriesSatisfy_pure]
    | none =>
        by_cases selected : cache.2 = index
        · simp only [root, StateT.run, found, selected, ite_true, allQueriesSatisfy_pure]
        · simpa only [root, StateT.run, found, selected, ite_false, bind_pure_comp,
            finish_queries_map_iff] using finish_coin_queries ($ᵗ PqxdhSecretInputKdf.RootOutput)
  have leaf (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
      (state : SlotViewType n source P KemSK) :
      ((erasedFinishRootLeaf (source := source) hmac index request word).run state).AllQueriesSatisfy RetainedServiceQuery := by
    by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
    · cases word with
      | literal value =>
          simp only [erasedFinishRootLeaf, StateT.run, admitted, ite_true, pure_bind]
          exact allQueriesSatisfy_pure _ _
      | atom =>
          simp only [erasedFinishRootLeaf, StateT.run, admitted, ite_true]
          apply allQueriesSatisfy_bind
          · exact (finish_queries_map_iff RetainedServiceQuery _ _).mpr (memo _ _)
          · intro actual; exact allQueriesSatisfy_pure _ _
    · simp only [erasedFinishRootLeaf, StateT.run, admitted, ite_false, pure_bind]
      exact allQueriesSatisfy_pure _ _
  simp only [erasedFinishRootProgram, StateT.run]
  apply allQueriesSatisfy_bind (leaf _ _ _)
  intro actual
  exact allQueriesSatisfy_pure _ _

/-- The complete original driver program supplies its retained-query condition with the real journal and root intercept. -/
theorem finish_erased_driver_queries {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : ObservedViewType n source P KemSK) :
    ((((simulateQ (erasedFinishDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply finish_queries_locals
  intro query current env state
  cases query with
  | inl query =>
      simpa only [erasedFinishDriver, erasedFinishBeaconRoot, StateT.run, finish_queries_map_iff] using
        finish_erased_root_queries setup.hmac rootIndex query state
  | inr query =>
      simpa only [erasedFinishDriver, erasedFinishBeaconOld, StateT.run, finish_queries_map_iff] using
        finish_erased_kernel_queries setup selected pairs publicKey challenge exposed owner oneTime
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some owner.kemHandle) query) state.2

/-- The original preparation restriction follows from its proved entering-view equality and literal kept construction. -/
theorem finish_prepare_queries {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    ((((prepare setup index packet).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have kept := finish_erased_prepare_queries setup index packet
    (projectedOwners direction position before.2.1.1 owners) environment (before.1, slotView direction position before.2)
  rw [← finish_prepare_view setup direction position index packet owners environment before] at kept
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mp kept

/-- The complete actual original driver has the internally proved restriction, without a caller query or state-frame promise. -/
theorem finish_driver_queries {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (direction : Direction) (position : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run owners).run environment).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have kept := finish_erased_driver_queries setup selected pairs publicKey challenge exposed owner oneTime rootIndex work
    (projectedOwners direction position before.2.1.1 owners) environment (before.1, slotView direction position before.2)
  rw [← finish_driver_program_view setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position work owners environment before] at kept
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mp kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_locals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_locals
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coin_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coin_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_cell_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_cell_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_coin_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_coin_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_hash_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_hash_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_provider_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_provider_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_auth_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_auth_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_prepare_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_kernel_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_kernel_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_root_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_root_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_driver_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_driver_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_prepare_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_driver_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_prepare_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_auth_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_driver_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_kernel_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erased_root_queries]
