-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
/-! Actual word/native counter source laws are kept independent of the root comparison oracle. A private root/cache interpreter is allowed arbitrary replies and cache poststates while the executable source itself frames Native. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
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

def Quiet (query : (WordSpec).Domain) : Prop := match query with
  | .inl (.inl .get) | .inl (.inl (.world _)) | .inl (.inl (.primitive _)) | .inl (.inr (.writer _)) | .inl (.inr (.record _)) => True
  | .inl _ => False
  | _ => True

private theorem ambient_sessions (query : (Ambient (n := n) (source := source) (E := E)).Domain)
    (before : Native (n := n) (source := source) (P := P))
    (result : (Ambient (n := n) (source := source) (E := E)).Range query × Native (n := n) (source := source) (P := P))
    (quiet : Quiet (KemSK := KemSK) (.inl query)) (called : result ∈ support ((nativeAmbient query).run before)) :
    result.2.1.server.sessions = before.1.server.sessions := by
  rcases query with native | current
  · cases native with
    | get => simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
        RegistrationNativeKemServerInterface.other, StateT.run, map_pure, mem_support_pure_iff] at called; cases called; rfl
    | world query =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
        RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map, support_map, Set.mem_image] at called
      obtain ⟨actual, _, same⟩ := called
      cases same; rfl
    | primitive query =>
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions
        setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before result called
    | _ => exact False.elim quiet
  · cases current with
    | record query =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
        RegistrationNativePlatformPackedState.pack, StateT.run, support_map, Set.mem_image] at called
      obtain ⟨actual, reached, same⟩ := called
      cases same
      cases query with
      | inl server =>
        change actual ∈ support ((Prod.map id RegistrationNativeKemServerState.mask <$>
          ((fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1 result.2)) <$>
            RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inl server))) before.1.server.world.world.1)).run before.2) at reached
        simp only [StateT.run_map, Functor.map_map, support_map, Set.mem_image] at reached
        obtain ⟨sample, _, same⟩ := reached
        cases same; rfl
      | inr beacon =>
        rcases beacon with ⟨owner, input⟩
        cases input with
        | inl plaintext =>
          cases found : before.1.beacons[owner]? with
          | none =>
            simp only [RegistrationNativePlatformOrdinaryKemHandler.record, found, map_pure] at reached
            cases reached; rfl
          | some chosen =>
            simp only [RegistrationNativePlatformOrdinaryKemHandler.record, found] at reached
            change actual ∈ support ((Prod.map id RegistrationNativeKemServerState.mask <$>
              ((fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1 result.2)) <$>
                RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inr (chosen.worldOwner, .inl plaintext)))) before.1.server.world.world.1)).run before.2) at reached
            simp only [StateT.run_map, Functor.map_map, support_map, Set.mem_image] at reached
            obtain ⟨sample, _, same⟩ := reached
            cases same; rfl
        | inr raw =>
          cases found : before.1.beacons[owner]? with
          | none =>
            simp only [RegistrationNativePlatformOrdinaryKemHandler.record, found, map_pure] at reached
            cases reached; rfl
          | some chosen =>
            simp only [RegistrationNativePlatformOrdinaryKemHandler.record, found] at reached
            change actual ∈ support ((Prod.map id RegistrationNativeKemServerState.mask <$>
              ((fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1 result.2)) <$>
                RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inr (chosen.worldOwner, .inr raw)))) before.1.server.world.world.1)).run before.2) at reached
            simp only [StateT.run_map, Functor.map_map, support_map, Set.mem_image] at reached
            obtain ⟨sample, _, same⟩ := reached
            cases same; rfl
    | writer query =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
        RegistrationNativePlatformPackedState.pack, StateT.run, StateT.lift, bind_pure_comp,
        support_map, Set.mem_image] at called
      obtain ⟨actual, reached, same⟩ := called
      cases same
      change actual ∈ support (((fun value => (value, before.1)) <$> writer query).run before.2) at reached
      rw [StateT.run_map, support_map, Set.mem_image] at reached
      obtain ⟨draw, _, same⟩ := reached
      cases same; rfl
    | _ => exact False.elim quiet

/-- Allowed actual word-mode queries retain the native session roster. -/
private theorem mode_query_sessions (exposed : Bool) (query : (WordSpec).Domain) (before : WordState)
    (result : (WordSpec).Range query × WordState)
    (quiet : Quiet query)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup nativeAmbient selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  case inl =>
    change result ∈ support ((fun actual => (actual.1, (actual.2, before.2))) <$>
      (nativeAmbient ambientQuery).run before.1) at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact ambient_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer ambientQuery before.1 actual quiet sampled
  case inr.inl.inl.inl =>
    change result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).wordKernel (.inl (.inl otherQuery))).run before) at called
    rw [(RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).word_other otherQuery] at called
    exact let ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ called
      (congrArg (fun result : _ × WordState => result.2.1.1.server.sessions) same).trans
        (ambient_sessions setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer
          (.inl (.primitive otherQuery)) before.1 actual True.intro sampled)
  case inr.inl.inl.inr.inr =>
    cases exposed
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, StateT.lift, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp, Functor.map_map] at called
    all_goals exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
      congrArg (fun result : _ × WordState => result.2.1.1.server.sessions) same)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, StateT.monad_pure_def, StateT.pure, Functor.map_map, map_pure, mem_support_pure_iff] at called
  all_goals first
    | exact congrArg (fun result : _ × WordState => result.2.1.1.server.sessions) called
    | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
        congrArg (fun result : _ × WordState => result.2.1.1.server.sessions) same)

/-- Allowed actual root-model queries retain the native session roster for arbitrary root replies. -/
theorem root_model_sessions
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (query : (WordSpec).Domain) (before : WordState × Cache)
    (result : (WordSpec).Range query × (WordState × Cache))
    (quiet : Quiet query)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed query).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  rcases query with ambientQuery | ((primitive | request) | hmacQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run] at called
  all_goals obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  all_goals first
    | rfl
    | exact mode_query_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate exposed _ before.1 actual quiet sampled


/-- Every supported adaptive program using only these actual callbacks preserves the roster. -/
theorem program_sessions {Value : Type}
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (work : OracleComp WordSpec Value) (before : WordState × Cache) (result : Value × (WordState × Cache))
    (quiet : work.AllQueriesSatisfy (Quiet (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed) work).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact (ih reply middle result (quiet.2 reply) rest).trans
      (root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before (reply, middle) quiet.1 first)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.root_model_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.root_model_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions
