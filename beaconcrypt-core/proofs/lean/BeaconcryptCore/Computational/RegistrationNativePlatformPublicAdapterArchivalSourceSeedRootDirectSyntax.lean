-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase
/-! The complete corrected Word Finish body is audited from its literal free program. Its World installs contain known kernels. Root/KEM replies are unrestricted; no native replacement occurs inside this body. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax
open RegistrationNativePlatformPublicAdapterArchivalWordServerInterface (Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (WordM)
variable {n : Nat} {KemSK E Auxiliary A B I : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Allowed : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (.world (.inr capability))) => ¬RegistrationNativeSeedDelayFrames.ReadsSeed capability
  | .inl (.inl (.world (.inl _))) => True
  | .inl (.inl (.primitive _)) => True
  | .inl (.inl _) => False
  | .inr (.inl (.inl (.inl _))) => False
  | _ => True

local notation "Safe" => Allowed (n := n) (source := source) (E := E) (KemSK := KemSK)

def Quiet (work : WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A) : Prop :=
  ∀ owners environment, AllQueriesSatisfy ((work.run owners).run environment) Safe

private theorem simulate_safe {J : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, AllQueriesSatisfy (impl query) Safe) (work : OracleComp spec A) :
    AllQueriesSatisfy (simulateQ impl work) Safe := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (safe query) ih

private theorem restrict_safe (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (worldOnly : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld)
    (known : AllQueriesSatisfy work (fun query => ¬RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Hidden (KemSK := KemSK) query)) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld (n := n) (source := source) (E := E) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict work worldOnly))
      (Allowed (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rcases query with worldQuery | kemQuery
    · apply allQueriesSatisfy_bind
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, allQueriesSatisfy_query_iff]
        cases worldQuery with
        | inl coin => trivial
        | inr capability => exact ((allQueriesSatisfy_query_bind_iff _ _ _).mp known).1
      · intro reply
        exact ih reply _ (((allQueriesSatisfy_query_bind_iff _ _ _).mp known).2 reply)
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp worldOnly).1)

private theorem frontend_safe (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A)
    (worldOnly : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (known : RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Quiet work) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work worldOnly) := by
  intro owners environment
  classical
  apply restrict_safe _ (worldOnly owners environment)
  apply (isQueryBoundP_zero_iff _ _).mp
  simpa only [not_not] using known owners environment

private theorem pure_quiet (value : A) : Quiet (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment
  trivial
private theorem bind_quiet (work : WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A)
    (next : A → WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) B)
    (first : Quiet work) (later : ∀ value, Quiet (next value)) : Quiet (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

private theorem primitive_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query) Safe := by
  rcases query with (otherQuery | kemQuery) | request
  · apply simulate_safe
    intro coin
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, allQueriesSatisfy_query_iff]
    trivial
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, allQueriesSatisfy_query_iff]
    trivial
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, allQueriesSatisfy_query_iff]
    trivial

private theorem agreement_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime query).run environment) Safe := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact simulate_safe _ (primitive_safe setup owner oneTime) _

private theorem agreement_program_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec A)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    AllQueriesSatisfy ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment) Safe := by
  induction work using OracleComp.inductionOn generalizing environment with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (agreement_safe setup owner oneTime query environment) (fun middle => ih middle.1 middle.2)

private theorem continuation_known (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (agreed : RustM agreement.AgreementEffect) :
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Quiet
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement (n := n) (Auxiliary := Auxiliary) setup wire index owner agreed) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement
  cases agreed with
  | fail error | div => exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet _) (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)
  | ok phase =>
    cases phase <;> first
      | exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet _) (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)
      | apply RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.simulate_quiet RegistrationRecordPrimitives.Spec _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.record_quiet setup wire) _)
    intro opened
    cases opened with
    | fail error | div => exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet _) (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)
    | ok result => cases result with
      | Err error => exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet _) (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)
      | Ok established => exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.install_quiet index owner established

private theorem continuation_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner agreed) :=
  frontend_safe _ _ (continuation_known setup wire index owner _)

private theorem afterAuthentication_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime authenticated) := by
  intro owners environment
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication
  apply allQueriesSatisfy_bind (agreement_program_safe setup owner oneTime _ environment)
  intro agreed
  exact continuation_safe setup wire index owner agreed.1 owners agreed.2

private theorem rejected_safe (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (n := n) (E := E) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (Auxiliary := Auxiliary) owner reply)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)) := by
  apply frontend_safe
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _
    (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet _)
    (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)

/-- The pre-verification rejection write-back (c5ed42a8) makes no hidden request. -/
private theorem restored_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (n := n) (E := E) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored (Auxiliary := Auxiliary) index owner reply)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner reply)) := by
  apply frontend_safe
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _
    (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.modify_quiet _)
    (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet _)

private theorem choice_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime reply) := by
  cases reply with
  | fail error | div => exact rejected_safe owner _
  | ok reply => cases reply with
    | Err previous =>
      cases previous with
      | Rejected _ => exact restored_safe index owner _
      | Aborted _ => exact rejected_safe owner _
    | Ok authenticated => exact afterAuthentication_safe setup wire index owner oneTime authenticated

private theorem active_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active
  apply bind_quiet
  · apply frontend_safe
    exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet _ _
      (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.modify_quiet _)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.simulate_quiet RegistrationAuthenticationExecutor.Spec _
        (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.authentication_quiet setup) _)
  · exact choice_safe setup wire index owner oneTime

/-- Every branch of the literal corrected Finish body uses no hidden kernel installation or native replacement; this audit is independent of all root replies. -/
theorem finish_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary)
      setup wire index packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish
  apply bind_quiet _ _ (by intro owners environment; trivial)
  intro owners
  split
  · exact pure_quiet _
  · rename_i owner _
    split
    · rename_i pending oneTime _
      split
      · exact pure_quiet _
      · exact pure_quiet _
      · exact active_safe setup wire index owner oneTime pending _ packet
    all_goals exact pure_quiet _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax.finish_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax.finish_safe
