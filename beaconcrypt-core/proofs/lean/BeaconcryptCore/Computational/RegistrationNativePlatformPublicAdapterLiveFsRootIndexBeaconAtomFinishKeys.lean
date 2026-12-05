-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRosterFrame
/-! Every Beacon agreement request and program preserves its real installed KEM rows. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E Auxiliary Value P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
private theorem simulate_zero {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp WordSpec))
    (zero : ∀ query, (implementation query).IsQueryBoundP (Creates (KemSK := KemSK)) 0) (work : OracleComp oracle Value) :
    (simulateQ implementation work).IsQueryBoundP (Creates (KemSK := KemSK)) 0 :=
  (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim) (fun query _ => zero query)
private def KernelCreate : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inl (.inr (.inl .create)) => True
  | _ => False
private instance : DecidablePred (KernelCreate (KemSK := KemSK)) := fun query => by
  unfold KernelCreate
  split <;> infer_instance
private theorem primitive_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).IsQueryBoundP
      (Creates (KemSK := KemSK)) (if KernelCreate query then 1 else 0) := by
  rcases query with (other | kem) | root
  · apply simulate_zero
    exact fun query => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
      Creates, isQueryBoundP_query_iff]
  · rcases kem with pool | key
    · cases pool <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        Creates, KernelCreate, isQueryBoundP_query_iff]
    · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        Creates, KernelCreate, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      Creates, KernelCreate, isQueryBoundP_query_iff]
private theorem primitive_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (KernelCreate (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime) work).IsQueryBoundP
      (Creates (KemSK := KemSK)) cap :=
  bounded.simulateQ_of_step
    (fun query marked => by simpa only [marked, ite_true] using primitive_bound (n := n) (E := E) setup owner oneTime query)
    (fun query unmarked => by simpa only [unmarked, ite_false] using primitive_bound (n := n) (E := E) setup owner oneTime query)

private theorem beacon_kernel_zero (handle : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some handle) selected).IsQueryBoundP
      (KernelCreate (KemSK := KemSK)) 0 := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, KernelCreate,
    isQueryBoundP_query_iff, isQueryBoundP_pure]
  rename_i ciphertext
  cases ciphertext <;> simp [KernelCreate, isQueryBoundP_map_iff, isQueryBoundP_query_iff]

private theorem agreement_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  exact (isQueryBoundP_map_iff _ _ 0).2
    (primitive_program setup owner oneTime _ 0 (beacon_kernel_zero owner.kemHandle selected))

private theorem agreement_program_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 :=
  (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible _ => impossible.elim)
    (fun query _ state => agreement_zero (n := n) (E := E) setup owner oneTime query state) environment


variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

private theorem program_keys {Value : Type} (work : OracleComp WordSpec Value) (bounded : work.IsQueryBoundP (Creates (KemSK := KemSK)) 0)
    (before : ModelState) (result : Value × ModelState) (called : result ∈ support ((simulateQ modelService work).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    subst called
    rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, first, rest⟩ := called
    have quiet : ¬Creates query := by
      rcases bounded.1 with absent | impossible
      · exact absent
      · exact absurd impossible (Nat.lt_irrefl 0)
    exact (ih middle.1 (by simpa only [quiet, ite_false] using bounded.2 middle.1) middle.2 result rest).trans
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_keys setup ambient selected pairs publicKey challenge candidate root exposed query quiet before middle first)

theorem agreement_keys (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment finalEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (before after : ModelState) (reply : Value)
    (called : ((reply, finalEnv), after) ∈ support ((simulateQ modelService
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime) work).run environment)).run before)) :
    after.1.2.1.1.keys = before.1.2.1.1.keys :=
  program_keys setup ambient selected pairs publicKey challenge candidate root exposed _
    (agreement_program_zero setup owner oneTime work environment) before ((reply, finalEnv), after) called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.agreement_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.agreement_keys
