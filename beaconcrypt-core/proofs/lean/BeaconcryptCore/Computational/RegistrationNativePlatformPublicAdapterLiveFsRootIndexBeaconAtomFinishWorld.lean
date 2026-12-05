-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationResponseNormal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! World-only source callbacks retain their actual outcomes and preserve the private root history and installed KEM rows. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (restrict wordWorld frontend OnlyWorld Quiet)
open RegistrationNativeBeaconFrontend (M)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
private theorem restrict_query {Value : Type} (request : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (next : (PqxdhRecordLiftInterface.EnvEffects n).Range request → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next) allowed =
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query request) >>= fun reply => restrict (next reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

private theorem restrict_support {Value : Type} (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (value : Value)
    (present : value ∈ support (simulateQ (wordWorld (n := n) (source := source) (E := E) (KemSK := KemSK)) (restrict work allowed))) :
    value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure result =>
    have same : restrict (pure result : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) allowed = pure result := rfl
    rw [same, simulateQ_pure, mem_support_pure_iff] at present
    rw [present, mem_support_pure_iff]
  | query_bind query next ih =>
    rcases query with request | kemQuery
    · rw [restrict_query] at present
      simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at present
      obtain ⟨reply, _, rest⟩ := present
      simp only [mem_support_bind_iff]
      exact ⟨reply, by simp, ih reply _ rest⟩
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)


theorem frontend_support {Value : Type} (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (quiet : Quiet work)
    (owners : Owners) (environment : Env) (before after : ModelState) (result : (Value × Owners) × Env)
    (called : (result, after) ∈ support ((simulateQ modelService (((frontend (E := E) work quiet).run owners).run environment)).run before)) :
    result ∈ support ((work.run owners).run environment) := by
  apply restrict_support _ _ result
  apply OracleComp.support_simulateQ_run'_subset modelService _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨(result, after), called, rfl⟩

theorem frontend_frame {Value : Type} (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (quiet : Quiet work)
    (owners : Owners) (environment : Env) (before after : ModelState) (result : (Value × Owners) × Env)
    (called : (result, after) ∈ support ((simulateQ modelService (((frontend (E := E) work quiet).run owners).run environment)).run before)) :
    after.1.2.2 = before.1.2.2 ∧ after.1.2.1.1.keys = before.1.2.1.1.keys := by
  change (result, after) ∈ support ((simulateQ modelService
    (simulateQ wordWorld (restrict ((work.run owners).run environment) (quiet owners environment)))).run before) at called
  rw [← QueryImpl.simulateQ_compose] at called
  apply OracleComp.simulateQ_run_preserves_inv_of_query (modelService ∘ₛ wordWorld)
    (fun state => state.1.2.2 = before.1.2.2 ∧ state.1.2.1.1.keys = before.1.2.1.1.keys) ?_
    _ before ⟨rfl, rfl⟩ (result, after) called
  intro query current prior reached supported
  simp only [QueryImpl.apply_compose, wordWorld, simulateQ_spec_query] at supported
  have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history
    setup ambient selected pairs publicKey challenge candidate exposed root (.inl (.inl (.world query))) current reached supported
  have keys := RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_keys
    setup ambient selected pairs publicKey challenge candidate root exposed (.inl (.inl (.world query)))
    (by simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates]) current reached supported
  have historyEq : reached.2.1.2.2 = current.1.2.2 := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance] using history
  exact ⟨historyEq.trans prior.1, keys.trans prior.2⟩

theorem rejected_result {Value : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : Owners) (environment : Env) (before after : ModelState) (result : (Value × Owners) × Env)
    (called : (result, after) ∈ support ((simulateQ modelService
      (((frontend (E := E) (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)).run owners).run environment)).run before)) :
    result.1.1 = reply := by
  have actual := frontend_support setup ambient selected pairs publicKey challenge candidate root exposed _ _ owners environment before after result called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected, seqRight_eq_bind,
    StateT.run_bind, mem_support_bind_iff, StateT.run_pure, mem_support_pure_iff] at actual
  obtain ⟨middle, _, same⟩ := actual
  exact congrArg (fun outcome => outcome.1.1) same


/-- A pre-verification rejection (c5ed42a8) writes back the stored phase and returns its literal reply. -/
theorem restored_result {Value : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : Owners) (environment : Env) (before after : ModelState) (result : (Value × Owners) × Env)
    (called : (result, after) ∈ support ((simulateQ modelService
      (((frontend (E := E) (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner reply)).run owners).run environment)).run before)) :
    result.1.1 = reply := by
  have actual := frontend_support setup ambient selected pairs publicKey challenge candidate root exposed _ _ owners environment before after result called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, mem_support_pure_iff] at actual
  exact congrArg (fun outcome => outcome.1.1) actual

theorem native_simulation_support {J Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary))
    (work : OracleComp oracle Value) (owners : Owners) (environment : Env) (result : (Value × Owners) × Env)
    (called : result ∈ support (((simulateQ implementation work).run owners).run environment)) :
    result.1.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation.flattenStateT work (owners, environment)
  rw [StateT.run'_eq, simulateQ_flattenStateT_run, bind_pure_comp, support_map, support_map]
  exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ called)

theorem prepare_shape (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket) (owners : Owners) (environment : Env) (before after : ModelState)
    (result : (RustM RegistrationResponseExecutor.ResponseResult × Owners) × Env)
    (called : (result, after) ∈ support ((simulateQ modelService
      (((frontend (E := E) (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run owners).run environment)).run before)) :
    RegistrationResponseNormal.Shape pending (match packet with | none => .None | some value => .Some value) result.1.1 := by
  have actual := frontend_support setup ambient selected pairs publicKey challenge candidate root exposed _ _ owners environment before after result called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind] at actual
  have raw := native_simulation_support (RegistrationNativeBeaconFrontend.authentication setup source) _ _ environment result actual
  cases packet <;> exact RegistrationResponseNormal.begin_shape pending _ result.1.1 raw

theorem continuation_completed (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (application : Pqxdh.Bytes) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (called : (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed).run owners).run environment)).run before)) :
    ∃ completed word, agreed = .ok ⟨.BeaconComplete completed, word⟩ := by
  cases agreed with
  | fail error =>
    have same := rejected_result setup ambient selected pairs publicKey challenge candidate root exposed owner
      (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before after _ called
    cases same
  | div =>
    have same := rejected_result setup ambient selected pairs publicKey challenge candidate root exposed owner
      (.div : RustM (Option Pqxdh.Bytes)) owners environment before after _ called
    cases same
  | ok frame =>
    rcases frame with ⟨effect, word⟩
    cases effect
    all_goals first
      | exact ⟨_, word, rfl⟩
      | have same := rejected_result setup ambient selected pairs publicKey challenge candidate root exposed owner
          (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before after _ called
        cases same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.frontend_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.frontend_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.frontend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.frontend_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.rejected_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.rejected_result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.native_simulation_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.native_simulation_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.prepare_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.prepare_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.continuation_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.continuation_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.restored_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.restored_result
