-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordNativeCounter
/-! Actual native metadata commits preserve the parsed selector around Beacon lifecycle callbacks, with the real installed Get mask and arbitrary private root/cache replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed

/-- The actual Beacon current-state commit preserves the Server session roster. -/
theorem native_commit_sessions {Value : Type}
    (body : (Value × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
        (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  simp only [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before, pure_bind] at called
  simp only [root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed,
    pure_bind, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
  exact congrArg (fun result : Value × ModelState => result.2.1.1.1.server.sessions) called

omit primitives in
private theorem noPut_simulate {J Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp WordSpec))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn (C := fun part => (simulateQ implementation part).AllQueriesSatisfy Quiet)
    (fun _ => allQueriesSatisfy_pure _ _)
    (fun query _next ih => allQueriesSatisfy_bind (safe query) ih) work

omit primitives in
private theorem world_noPut {Auxiliary Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  noPut_simulate _ (fun _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, Quiet]) _

omit primitives in
private theorem primitive_noPut (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  match query with
  | .inl (.inl _) => noPut_simulate _
      (fun _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, Quiet]) _
  | .inl (.inr _) => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Quiet]
  | .inr _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Quiet]

omit primitives in
private theorem agreement_noPut {Auxiliary : Type}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime query).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  exact (isQueryBound_map_iff _ _ () _ _).2
    (noPut_simulate _ (primitive_noPut setup owner oneTime) _)

omit primitives in
private theorem agreement_program_noPut {Auxiliary Value : Type}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn
    (C := fun part => ∀ current : RegistrationWorldAgreementCompiler.EnvState Auxiliary,
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) part).run current).AllQueriesSatisfy Quiet)
    (fun _ _ => allQueriesSatisfy_pure _ _)
    (fun query _next ih current => allQueriesSatisfy_bind (agreement_noPut setup owner oneTime query current)
      (fun reply => ih reply.1 reply.2)) work environment

omit primitives in
private theorem afterAuthentication_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  allQueriesSatisfy_bind (agreement_program_noPut setup owner oneTime _ environment)
    (fun agreed => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2)

omit primitives in
private theorem choice_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  match reply with
  | .fail _ => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .div => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .ok (.Err (.Rejected _)) => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment
  | .ok (.Err (.Aborted _)) => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .ok (.Ok authenticated) => afterAuthentication_noPut setup wire index owner oneTime authenticated owners environment

omit primitives in
private theorem active_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  allQueriesSatisfy_bind (world_noPut _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
    (fun checked => choice_noPut setup wire index owner oneTime checked.1.1 checked.1.2 checked.2)

omit primitives in
private theorem finish_body_noPut {Auxiliary : Type} (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).AllQueriesSatisfy
      (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some owner =>
    cases phase : owner.phase
    all_goals simp only [phase, StateT.run_pure, allQueriesSatisfy_pure]
    case initSent pending oneTime =>
      cases abortedEq : pending.aborted_state
      all_goals first | exact allQueriesSatisfy_pure _ _ | exact active_noPut setup wire index owner oneTime pending _ packet owners environment

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain

/-- Complete actual Finish retains the Server session roster on all owner, phase, authentication and failure branches, including its native opening and final current-state commit. -/
theorem finish_sessions (finishWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup finishWire index packet)).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  change result ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup finishWire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, simulateQ_spec_query] at called
  exact let ⟨opening, got, ⟨body, finished, committed⟩⟩ := called
    (native_commit_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      body.1 body.2 result committed).trans
      ((program_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        _ opening.2 body
        (finish_body_noPut setup finishWire index packet opening.1.beacons (RegistrationWorldAgreementCompiler.erase opening.1.server.world)) finished).trans
        (root_model_sessions setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
          (.inl (.inl .get)) before opening True.intro got))


#guard_full_output_values finish_sessions includes [native_commit_sessions, program_sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish.native_commit_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish.native_commit_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish.finish_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish.finish_sessions
