-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage

/-! The same actual warm dictionary implements every source SDK leaf. Its same-run embedding is maintained internally; the native projection retains all local platform, provider/backend, World and common cache coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)

abbrev ActualState (n : Nat) (KemSK ProviderState P : Type) := (PublicState P × Bool) × Source n KemSK ProviderState

def project (before : ActualState n KemSK ProviderState P) : NativeState n KemSK ProviderState P := (before.1,view before.2)

omit primitive in
private theorem normalized_embed (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (before : State n KemSK ProviderState) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize (embed materials before) = embed materials before := rfl

omit primitive in
private theorem server_stage {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work)) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) := by
  have same : simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work := by
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun handler => simulateQ handler work)
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server]
  rw [same]

omit primitive in
private theorem lift_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X : Type}
    (work : M X) (before : S) :
    (StateT.lift work : StateT S M X) before = (fun answer => (answer,before)) <$> work := bind_pure_comp _ _

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

noncomputable def controller (query : RegistrationNativePlatformServerFrontendProgram.Request) :
    StateT (PublicState P × Bool) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))
      (RegistrationNativePlatformServerFrontendProgram.Spec.Range query) := fun before =>
  simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder) query).run before)

noncomputable def target (query : RegistrationNativePlatformServerFrontendProgram.Request) :
    StateT (ActualState n KemSK ProviderState P) ProbComp (RegistrationNativePlatformServerFrontendProgram.Spec.Range query) :=
  evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    (controller setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query)

/-- All five literal compiled SDK leaves have the same actual native effect/demand service, without success, nonce or whole-run premises. -/
theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (target setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder query).run (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve query).run (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  cases query with
  | adHash pending =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source setup codec route wire sign seed scalar candidate provider key
      (RegistrationNativePlatformServerRestrictedService.adHash pending) localState
      (embed (table selectedSlot key knownKeys nonces) before)
    rw [normalized_embed] at actual
    simp only [target, controller, evaluate, StateT.run, Functor.map_map, project, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage, server_stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target] at actual ⊢
    convert actual using 1
    rfl
  | pin current =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source setup codec route wire sign seed scalar candidate provider key
      (RegistrationNativePlatformServerRestrictedService.pin current) localState (embed (table selectedSlot key knownKeys nonces) before)
    rw [normalized_embed] at actual
    simp only [target, controller, evaluate, StateT.run, Functor.map_map, project, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage, StateT.run, server_stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target] at actual ⊢
    convert actual using 1; rfl
  | reserve =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source setup codec route wire sign seed scalar candidate provider key
      (RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve)) localState
        (embed (table selectedSlot key knownKeys nonces) before)
    rw [normalized_embed] at actual
    simp only [target, controller, evaluate, StateT.run, Functor.map_map, project, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage, StateT.run, server_stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target] at actual ⊢
    convert actual using 1; rfl
  | present keyId =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source setup codec route wire sign seed scalar candidate provider key
      (RegistrationNativePlatformEffectCompiler.effect (.inr (.peerPresent keyId))) localState
        (embed (table selectedSlot key knownKeys nonces) before)
    rw [normalized_embed] at actual
    simp only [target, controller, evaluate, StateT.run, Functor.map_map, project, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower,
      RegistrationNativePlatformEffectCompiler.effect, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      StateT.run, lift_apply, simulateQ_spec_query, simulateQ_map,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target] at actual ⊢
    convert actual using 1; rfl
  | service control initial message =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer converted length reserve selectedSlot knownKeys nonces placeholder control initial message localState before
    have native := RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service_source setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer control initial message localState (embed (table selectedSlot key knownKeys nonces) before)
    have joined := actual.trans native
    simp only [target, controller, evaluate, StateT.run, Functor.map_map, project, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target] at joined ⊢
    convert joined using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source
