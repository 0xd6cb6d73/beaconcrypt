-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService

/-! The native Server dictionary retains the literal original five-leaf SDK controller, full eager material service, native signing/platform state and shared World/cache. Component history is omitted only because these native source bodies do not read it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer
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







open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (realEffects)

omit primitive in
private theorem bind_apply {M : Type → Type} [Monad M] {S X Y : Type}
    (work : StateT S M X) (next : X → StateT S M Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

omit primitive in
private theorem lift_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X : Type}
    (work : M X) (before : S) :
    (StateT.lift work : StateT S M X) before = (fun result => (result,before)) <$> work := bind_pure_comp _ _

omit primitive in
private theorem pure_apply {M : Type → Type} [Monad M] {S X : Type} (value : X) (before : S) :
    (pure value : StateT S M X) before = pure (value,before) := rfl

abbrev NativeState (n : Nat) (KemSK ProviderState P : Type) := (PublicState P × Bool) × View n KemSK ProviderState

noncomputable def world : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n)
    (StateT (View n KemSK ProviderState) ProbComp) := fun query before =>
  (fun result => (result.1, (before.1, result.2))) <$> (realEffects query).run before.2

omit primitive in
private theorem world_program {X : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X)
    (before : View n KemSK ProviderState) :
    (simulateQ world work).run before =
      (fun result => (result.1, (before.1, result.2))) <$> (simulateQ realEffects work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [show (world query).run before = (fun result => (result.1,(before.1,result.2))) <$> (realEffects query).run before.2 from rfl,
      bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (before.1,result.2)

noncomputable def dictionary : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n)
    (StateT (View n KemSK ProviderState) ProbComp)
  | .inl message => RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup codec route wire sign seed scalar candidate provider message
  | .inr query => world query

omit primitive in
private theorem effects_program {X : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X) :
    simulateQ (dictionary setup codec route wire sign seed scalar candidate provider)
      (simulateQ RegistrationNativePlatformServerFrontendCompiler.embed work) = simulateQ world work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformServerFrontendCompiler.embed, simulateQ_spec_query, dictionary]

noncomputable def effects {X : Type} (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X) :
    StateT (NativeState n KemSK ProviderState P) ProbComp X := fun before =>
  (fun result => (result.1, ((result.2.1, before.1.2), (before.2.1, result.2.2)))) <$>
    (evaluate realEffects work).run (before.1.1, before.2.2)

noncomputable def evaluateNative {X : Type} (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X) :
    StateT (NativeState n KemSK ProviderState P) ProbComp X := fun before =>
  (fun result => (result.1.1, ((result.1.2, before.1.2), result.2))) <$>
    (simulateQ (dictionary setup codec route wire sign seed scalar candidate provider) (work.run before.1.1)).run before.2

omit primitive in
private theorem effects_source {X : Type} (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X)
    (before : NativeState n KemSK ProviderState P) :
    (effects work).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (RegistrationNativePlatformServerFrontendCompiler.liftEffects work)).run before := by
  have raw := world_program (work.run before.1.1) before.2
  dsimp only [StateT.run] at raw
  simp only [effects, evaluateNative, RegistrationNativePlatformServerFrontendCompiler.liftEffects,
    StateT.run, effects_program, evaluate, Functor.map_map]
  rw [raw]
  simp only [Functor.map_map]

omit primitive in
private theorem native_pure {X : Type} (answer : X) :
    evaluateNative (n := n) (P := P) setup codec route wire sign seed scalar candidate provider (pure answer) = pure answer := by
  funext before
  simp only [evaluateNative, StateT.run, pure_apply, simulateQ_pure, map_pure]

omit primitive in
private theorem native_bind {X Y : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X)
    (next : X → StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) Y) :
    evaluateNative setup codec route wire sign seed scalar candidate provider (work >>= next) =
      (evaluateNative setup codec route wire sign seed scalar candidate provider work >>= fun value =>
        evaluateNative setup codec route wire sign seed scalar candidate provider (next value)) := by
  funext before
  simp only [evaluateNative, StateT.run, bind_apply, simulateQ_bind, map_bind, bind_map_left]

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)

noncomputable def target : QueryImpl RegistrationNativePlatformServerFrontendProgram.Spec
    (StateT (NativeState n KemSK ProviderState P) ProbComp)
  | .adHash pending => effects (RegistrationNativePlatformServerRestrictedService.adHash pending)
  | .pin current => effects (RegistrationNativePlatformServerRestrictedService.pin current)
  | .reserve => effects (RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve))
  | .present keyId => effects (RegistrationNativePlatformEffectCompiler.effect (.inr (.peerPresent keyId)))
  | .service control initial message => RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service
      setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message

/-- Every native Server leaf is exactly the original current source frontend compiler under the same actual material/effect dictionary. -/
theorem target_source (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : NativeState n KemSK ProviderState P) :
    (target setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve query).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve query)).run before := by
  cases query with
  | adHash pending => exact effects_source setup codec route wire sign seed scalar candidate provider _ before
  | pin current => exact effects_source setup codec route wire sign seed scalar candidate provider _ before
  | reserve => exact effects_source setup codec route wire sign seed scalar candidate provider _ before
  | present keyId => exact effects_source setup codec route wire sign seed scalar candidate provider _ before
  | service control initial message =>
    simp only [target, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service,
      RegistrationNativePlatformServerFrontendCompiler.target, RegistrationNativePlatformServerFrontendCompiler.service,
      evaluateNative, StateT.run, bind_apply, lift_apply, simulateQ_bind, simulateQ_spec_query,
      dictionary, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨choice, after⟩
    cases choice with
    | none => rfl
    | some choice =>
      exact effects_source setup codec route wire sign seed scalar candidate provider
        (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial choice)
        ((before.1.1,before.1.2),after)

/-- The literal original five-leaf source compiler composes through every adaptive SDK controller, preserving all native/platform outcomes. -/
theorem program_source {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : NativeState n KemSK ProviderState P) :
    (simulateQ (target setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve) work).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve) work)).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, native_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rw [native_bind, StateT.run_bind, StateT.run_bind,
      target_source setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve query before]
    apply bind_congr
    intro result
    exact ih result.1 result.2

/-- The same actual SDK Build controller includes one-use take, cancellation, pin, preflight, occupancy, transcript hashing, reserve and complete material/publication branches. -/
theorem build_source (handle : Nat) (application : Option (Slice U8))
    (current : RegistrationServerMaterialFrontend.State) (before : NativeState n KemSK ProviderState P) :
    (simulateQ (target setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve)
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current)).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
          ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current))).run before :=
  program_source setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.build_source
