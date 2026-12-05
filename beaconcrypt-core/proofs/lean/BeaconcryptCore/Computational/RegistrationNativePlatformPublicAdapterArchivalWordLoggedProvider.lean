-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider
import BeaconcryptCore.Computational.RegistrationNativeKemServerState
/-! Actual native request-history work precedes the concrete early-provider agreement. Root input bytes are absent from that log, so evaluated root descriptors preserve the same native mutation. Every complete native state and provider-history coordinate remains in the operational coupling. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider
open RegistrationNativeSecretWord (Word)
open PqxdhKemIndCca
variable {I KemSK T P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

def RootBlind (log : RegistrationAgreementExecutor.Request → T → T) : Prop :=
  ∀ left right, log (.root left) = log (.root right)

private theorem log_eval (candidate : MlKemSharedSecret) (log : RegistrationAgreementExecutor.Request → T → T)
    (blind : RootBlind log) (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    log (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery candidate selected) = log selected.1 := by
  rcases selected with ⟨query, word⟩
  cases query <;> first | rfl | exact blind _ _

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (log : RegistrationAgreementExecutor.Request → T → T) :
    QueryImpl RegistrationAgreementExecutor.Spec
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState (T := T) (KemSK := KemSK)) ProbComp) :=
  fun query before => (simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup other selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks query)).run (log query before.1, before.2)

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (log : RegistrationAgreementExecutor.Request → T → T) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK)) ProbComp) :=
  fun query before => (simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup other selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run (log query.1 before.1, before.2)

/-- The concrete native request mutation preserves the actual provider coupling because honest roots never log their input bytes. -/
theorem server_coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (log : RegistrationAgreementExecutor.Request → T → T) (blind : RootBlind log) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate)
      (actual setup other selected pairs publicKey challenge candidate checks log)
      (symbolic setup other selected pairs publicKey challenge candidate checks log) := by
  intro query before
  have same := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_coupled
    setup other selected pairs publicKey challenge candidate checks query (log query.1 before.1, before.2)
  simpa only [actual, symbolic, QueryImpl.compose, StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project,
    log_eval candidate log blind query] using same

def nativeLog (query : RegistrationAgreementExecutor.Request)
    (before : RegistrationNativeKemServerState.State n source × P) : RegistrationNativeKemServerState.State n source × P :=
  let state := RegistrationNativeKemServerState.mask before.1
  (RegistrationNativeKemServerState.mask {state with server := {state.server with world :=
    {state.server.world with requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded query}}}, before.2)

/-- Actual masked native request logging preserves the full platform state and excludes root input bytes. -/
theorem native_blind : RootBlind (nativeLog (n := n) (source := source) (P := P)) := fun _ _ => rfl

/-- Complete actual Server execution retains the literal native request tape, platform state and generated provider transcript under the concrete source logging mutation. -/
theorem native_server_execution (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT (RegistrationNativeKemServerState.State n source × P) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := RegistrationNativeKemServerState.State n source × P) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup other selected pairs publicKey challenge candidate checks nativeLog)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate checks nativeLog)
        (RegistrationAgreementExecutor.server control status authenticated)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server candidate _ _ _
    (server_coupled setup other selected pairs publicKey challenge candidate checks nativeLog native_blind)
      control status authenticated before

/-- The original native get/put implementation performs exactly the logged mutation used by the provider coupling and retains the entire private KEM pool. -/
theorem native_modify {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (checks : PqxdhServerAuthExperiment.Checks)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (query : RegistrationAgreementExecutor.Request) (before : RegistrationNativeKemServerState.State n source)
    (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (RegistrationNativeKemServerInterface.source setup codec checks route verify representation created)
      (RegistrationNativeKemServerInterface.modify fun state => {state with server := {state.server with world :=
        {state.server.world with requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded query}}})).run (before, pool) =
      pure ((), ((nativeLog (P := Unit) query (before, ())).1, pool)) := by
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemServerInterface.put, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.server_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.server_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_blind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_server_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_server_execution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_modify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider.native_modify

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider
