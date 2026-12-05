-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildRun
/-! Actual Server agreement retains the original stateful role backend, uncounted auxiliary draws, provider replies and request journal. Every local view and query condition is supplied by the actual callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement PqxdhRecordLiftInterface PqxdhKemIndCca CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- The actual returned classical role state replaces only its retained auxiliary field, with the original final current mask. -/
noncomputable def erasedServerAuxiliary (work : StateT RegistrationServerRoleBackend.State ProbComp A) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun actual => (actual.1, maskViewedSlot (source := source)
    ((replaceViewedServer (source := source) {before.1.1.1 with world :=
      {before.1.1.1.world with auxiliary := actual.2}} before.1.1, before.1.2), before.2))) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.1.world.auxiliary))

/-- Arbitrary actual auxiliary work keeps its SAME reply, uncounted draws and entire reached local view. -/
theorem server_auxiliary_view (direction : Direction) (position : Nat)
    (work : StateT RegistrationServerRoleBackend.State ProbComp A) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (ServerAccept.auxiliary work).run before =
      (erasedServerAuxiliary (source := source) work).run (slotView direction position before) := by
  simp only [ServerAccept.auxiliary, finishNative, nativeWork, erasedServerAuxiliary, StateT.run, Functor.map_map]
  rfl

/-- Original auxiliary draws add no selected raw-opening request. -/
theorem server_auxiliary_queries (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : SlotViewType n source P KemSK) :
    ((erasedServerAuxiliary (source := source) work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedServerAuxiliary, StateT.run, finish_queries_map_iff] using
    finish_coin_queries (work.run before.1.1.1.world.auxiliary)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Literal Server agreement primitives keep the original stateful classical action and routed KEM provider. -/
noncomputable def erasedServerKernel :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inl (.inl query) => erasedServerAuxiliary (RegistrationNativeKemBackend.serverOther setup checks representation seed query)
  | .inl (.inr query) => erasedFinishRoutedKem setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- Every actual Server primitive preserves the joint original reply and full entering-view computation. -/
theorem server_kernel_view (direction : Direction) (position : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before =
      (erasedServerKernel (source := source) setup checks representation seed selected pairs publicKey challenge exposed query).run
        (slotView direction position before) := by
  rcases query with (query | query) | query
  · exact server_auxiliary_view direction position _ before
  · exact finish_routed_kem_view setup selected pairs publicKey challenge exposed direction position (.inr query) before
  · rfl

/-- Each original Server primitive supplies the retained-query restriction internally. -/
theorem server_kernel_queries (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : SlotViewType n source P KemSK) :
    ((erasedServerKernel (source := source) setup checks representation seed selected pairs publicKey challenge exposed query).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  rcases query with (query | query) | query
  · exact server_auxiliary_queries _ _
  · change ((erasedFinishRoutedKem setup selected pairs publicKey challenge exposed (.inr query)).run before).AllQueriesSatisfy _
    rcases query with query | key
    · exact finish_erased_provider_queries _ _
    · cases exposed <;> exact finish_erased_provider_queries _ _
  · exact allQueriesSatisfy_pure _ _

/-- Journal the exact original request on the retained reached Environment and keep both actual masks. -/
noncomputable def erasedServerJournal (request : RegistrationAgreementExecutor.Request) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Unit := fun before =>
  let current := maskViewedSlot (source := source) before
  pure ((), maskViewedSlot (source := source)
    ((replaceViewedServer (source := source) {current.1.1.1 with world :=
      {current.1.1.1.world with requests := current.1.1.1.world.requests ++ RegistrationWorldAgreement.recorded request}}
      current.1.1, current.1.2), current.2))

/-- Actual request bookkeeping changes only its real reached Environment and preserves the original full local view. -/
theorem server_journal_view (direction : Direction) (position : Nat)
    (request : RegistrationAgreementExecutor.Request) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (ServerAccept.journal request).run before =
      (erasedServerJournal (source := source) request).run (slotView direction position before) := by
  rw [ServerAccept.journal_run]
  simp only [erasedServerJournal, StateT.run, map_pure]
  rfl

/-- Ordinary Server agreement executes the original request journal followed by the same primitive AST. -/
noncomputable def erasedServerOld :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) := fun query => do
  erasedServerJournal query.1
  simulateQ (erasedServerKernel setup checks representation seed selected pairs publicKey challenge exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)

/-- Complete original ordinary Server agreement threads its SAME supported primitive results and actual grown request journal. -/
theorem server_old_view (direction : Direction) (position : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before =
      (erasedServerOld (source := source) setup checks representation seed selected pairs publicKey challenge exposed query).run
        (slotView direction position before) := by
  simp only [ServerAccept.old, erasedServerOld, StateT.run_bind, map_bind]
  rw [← server_journal_view direction position query.1 before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  exact finish_state_program_view (slotView direction position) _ _
    (server_kernel_view setup checks representation seed selected pairs publicKey challenge exposed direction position) _ actual.2

/-- The whole actual ordinary primitive AST has its retained-query restriction without a caller predicate. -/
theorem server_old_queries (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : SlotViewType n source P KemSK) :
    ((erasedServerOld (source := source) setup checks representation seed selected pairs publicKey challenge exposed query).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  simp only [erasedServerOld, StateT.run]
  apply finish_queries_state
  exact server_kernel_queries setup checks representation seed selected pairs publicKey challenge exposed

/-- Actual authentication forwards each original unmasked charged hash and keeps the original pure signature checks. -/
noncomputable def erasedServerAuthenticationCalls (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    QueryImpl RegistrationAuthenticationExecutor.Spec
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .hash request => do
      let digest ← erasedResponseHash (RegistrationInputs.hashBytes request)
      pure (.Some (RegistrationAuthenticationShared.digestArray digest))
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 crypto request)

/-- The actual authentication callback keeps its SAME complete reply and reached local view, without a verification premise. -/
theorem server_authentication_calls_view (direction : Direction) (position : Nat)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      ((World.queries ∘ₛ ServerAccept.authenticationCalls crypto verify) query).run before =
      (erasedServerAuthenticationCalls (source := source) crypto verify query).run (slotView direction position before) := by
  cases query with
  | hash request =>
    have actual := congrArg (Functor.map (fun actual : CtxDigest × SlotViewType n source P KemSK =>
      (core.option.Option.Some (RegistrationAuthenticationShared.digestArray actual.1), actual.2)))
        (response_hash_view direction position (RegistrationInputs.hashBytes request) before)
    simp only [QueryImpl.apply_compose, ServerAccept.authenticationCalls,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
    simp only [erasedServerAuthenticationCalls, bind_pure_comp, StateT.run_map,
      Functor.map_map, Prod.map, id_eq, World.queries, responseHash] at actual ⊢
    convert actual using 1; rfl
  | mldsa request | ed25519 request => rfl

/-- Complete original pin-bound authentication applies only its original final current mask to the same reached state. -/
noncomputable def erasedServerAuthentication (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication)) := fun before =>
  (fun actual => (actual.1, maskViewedSlot (source := source) actual.2)) <$>
    (simulateQ (erasedServerAuthenticationCalls (source := source) crypto verify)
      (RegistrationAuthenticationExecutor.begin pin packet)).run before

/-- The complete original authentication controller retains every Rust result, original hash and signature check jointly. -/
theorem server_authentication_view (direction : Direction) (position : Nat)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (ServerAccept.authentication crypto verify pin packet).run before =
      (erasedServerAuthentication (source := source) crypto verify pin packet).run (slotView direction position before) := by
  unfold ServerAccept.authentication
  rw [finish_native_run, ← QueryImpl.simulateQ_compose]
  have actual := finish_state_program_view (slotView direction position) _ _
    (server_authentication_calls_view direction position crypto verify)
      (RegistrationAuthenticationExecutor.begin pin packet) before
  have mapped := congrArg (Functor.map (fun actual => (actual.1, maskViewedSlot (source := source) actual.2))) actual
  simpa only [erasedServerAuthentication, StateT.run, Functor.map_map, Prod.map, id_eq,
    slotView_mask_current] using mapped

/-- The actual authentication syntax supplies its retained-query restriction internally. -/
theorem server_authentication_queries (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : SlotViewType n source P KemSK) :
    ((erasedServerAuthentication (source := source) crypto verify pin packet).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have program {B : Type} (work : OracleComp RegistrationAuthenticationExecutor.Spec B)
      (state : SlotViewType n source P KemSK) :
      ((simulateQ (erasedServerAuthenticationCalls (source := source) crypto verify) work).run state).AllQueriesSatisfy
        RetainedServiceQuery := by
    apply finish_queries_state
    intro query current
    cases query with
    | hash request =>
      simp only [erasedServerAuthenticationCalls, bind_pure_comp, StateT.run_map, finish_queries_map_iff]
      simp only [erasedResponseHash, erasedPrimitiveWork, hashPrimitive, StateT.run,
        bind_pure_comp, finish_queries_map_iff, Known.hash, ctxQueries,
        simulateQ_spec_query, allQueriesSatisfy_query_iff, RetainedServiceQuery, RetainedKnownQuery]
    | mldsa request | ed25519 request => exact allQueriesSatisfy_pure _ _
  change ((fun actual : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      SlotViewType n source P KemSK => (actual.1, maskViewedSlot (source := source) actual.2)) <$>
    ((simulateQ (erasedServerAuthenticationCalls (source := source) crypto verify)
      (RegistrationAuthenticationExecutor.begin pin packet)).run before)).AllQueriesSatisfy RetainedServiceQuery
  generalize RegistrationAuthenticationExecutor.begin pin packet = work
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mpr (program work before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuxiliary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_auxiliary_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_auxiliary_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_auxiliary_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_auxiliary_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerJournal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerJournal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_journal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_journal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerOld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_old_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_old_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_old_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_old_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuthenticationCalls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuthenticationCalls
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_calls_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_calls_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerAuthentication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_auxiliary_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_routed_kem_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_old_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_journal_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_kernel_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_calls_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_view]
