-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordBundleCredit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Literal native callbacks preserve terminal owner positions through their actual source programs and complete private model states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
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


variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => WordState × Cache
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup nativeAmbient selected pairs publicKey challenge candidate root exposed
local notation "modelGet" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "modelPut" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
omit primitives in
private theorem output_support {J S Value : Type} {spec : OracleSpec J} (impl : QueryImpl spec (StateT S ProbComp))
    (work : OracleComp spec Value) (state : S) (result : Value × S) (called : result ∈ support ((simulateQ impl work).run state)) :
    result.1 ∈ support work :=
  support_simulateQ_run'_subset impl work state (by rw [StateT.run'_eq, support_map]; exact ⟨result, called, rfl⟩)

local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Literal" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)
local notation "compileLiteral" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile

noncomputable def terminalLiteralService : QueryImpl LiteralSpec (StateT ModelState ProbComp)
  | .inl (.inl query) => modelService (.inl query)
  | .inl (.inr (.inl .create)) => modelService (.inr (.inl (.inl (.inr (.inl .create)))))
  | .inl (.inr (.inl (.reveal handle))) => modelService (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | .inl (.inr (.inl (.decapsulate handle ciphertext))) => Option.map (RegistrationNativeSecretWord.Word.eval candidate) <$>
      modelService (.inr (.inl (.inl (.inr (.inl (.decapsulate handle ciphertext))))))
  | .inl (.inr (.inr key)) => Prod.map id (RegistrationNativeSecretWord.Word.eval candidate) <$>
      modelService (.inr (.inl (.inl (.inr (.inr key)))))
  | .inr (.inl request) => modelService (.inr (.inl (.inr (request, .literal candidate))))
  | .inr (.inr query) => modelService (.inr (.inr query))

local notation "sourceInterpreter" => terminalLiteralService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem literal_query_source
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    simulateQ modelService (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery query) =
      sourceInterpreter query.val :=
  match query with
  | ⟨.inl (.inl _), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      terminalLiteralService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl .create)), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      terminalLiteralService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.reveal _))), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      terminalLiteralService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.decapsulate _ _))), valid⟩ => False.elim valid
  | ⟨.inl (.inr (.inr _)), valid⟩ => False.elim valid
  | ⟨.inr (.inl _), valid⟩ => False.elim valid
  | ⟨.inr (.inr _), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      terminalLiteralService, simulateQ_spec_query]

theorem terminal_literal_source {Value : Type} (work : OracleComp LiteralSpec Value)
    (safe : work.AllQueriesSatisfy Literal) :
    simulateQ modelService (compileLiteral work safe) = simulateQ sourceInterpreter work := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
  rw [← QueryImpl.simulateQ_compose]
  have same : (modelService ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery) =
      (sourceInterpreter ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery) :=
    funext (fun query => by
      simpa only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery, simulateQ_spec_query] using
        (literal_query_source setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed query))
  rw [same, QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source]


local notation "trustedImpl" => (((sourceInterpreter ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed) ∘ₛ
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.old) ∘ₛ RegistrationNativeKemBeaconCompiler.trusted (mlSource := source))
theorem native_beacon_source {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemBeaconCompiler.beacon work)))).run before)) :
    ∃ body, body ∈ support ((simulateQ trustedImpl ((work.run before.1.1.1.beacons).run
        (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world))).run
        (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) ∧
      result.2.1.1.1.beacons = body.1.1.2 ∧ result.2.1.2.1.1.keys = body.2.1.2.1.1.keys := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  simp only [terminalLiteralService] at got readCurrent committed
  rw [modelGet before, mem_support_pure_iff] at got
  subst got
  rw [modelGet body.2, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [modelPut, mem_support_pure_iff] at committed
  subst committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  subst ended
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at ran
  exact ⟨body, ran, rfl, rfl⟩


attribute [local irreducible] RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create
  RegistrationNativeBeaconFrontend.prepare

theorem typed_create_done (typedWire : RegistrationNativeWire.Wire) (index : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ModelState) (result : RustM (Option Nat) × ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  have sourceCall := (congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Nat)) => result ∈ support (execution.run before))
      (terminal_literal_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.create edPin mlPin keyId)) True.intro))).mp called
  obtain ⟨body, ran, finalBeacons, _finalKeys⟩ := native_beacon_source setup checks wire route representation created credential view failure
    allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) before result sourceCall
  rw [finalBeacons]
  exact RegistrationNativeSecretWordLifecycleOwnerPhase.create_done setup index edPin mlPin keyId before.1.1.1.beacons
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) body.1 prior
    (output_support _ _ _ body ran)

theorem typed_bundle_done (typedWire : RegistrationNativeWire.Wire) (index target : Nat)
    (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.bundle target)))).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  have sourceCall := (congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Pqxdh.Bytes)) => result ∈ support (execution.run before))
      (terminal_literal_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.bundle target)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.bundle target)) True.intro))).mp called
  change result ∈ support ((simulateQ sourceInterpreter
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup target))).run before) at sourceCall
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at sourceCall
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := sourceCall
  simp only [terminalLiteralService] at got readCurrent committed
  rw [modelGet before, mem_support_pure_iff] at got
  subst got
  rw [modelGet body.2, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [modelPut, mem_support_pure_iff] at committed
  subst committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  subst ended
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at ran
  exact RegistrationNativePlatformSecretWordBundleCredit.program_done index setup target before.1.1.1.beacons
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) body.1 prior
    (output_support _ _ _ body ran)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.terminalLiteralService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.terminalLiteralService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.terminal_literal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.terminal_literal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.native_beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.native_beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_create_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_create_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_bundle_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_bundle_done
