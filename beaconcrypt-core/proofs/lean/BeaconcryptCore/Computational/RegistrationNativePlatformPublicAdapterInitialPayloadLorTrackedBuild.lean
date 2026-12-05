-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
/-! The complete Server SDK Build with the private challenge-slot tracker kept. The tracked native material/effect dictionary is the native dictionary of the warm source proofs in which every eager material demand additionally records its masked reply in the tracker (only while a challenge callback is marked active); every other effect leaves the tracker unchanged. Three exact statements are proved on the same execution, mirroring the untracked warm source chain: the tracked native Server leaves compose to the native source compiler under the tracked dictionary; the actual masked Server SDK controller, run under the tracked warm dictionary from any embedded material table, is jointly with the tracker the tracked native Server controller run from the projected native state (the representation invariant is derived from the actual execution); and the literal frontend Build callback, forwarded into the marked frontend interface, is the tracked native Build that updates the same Server/control and receipts, keeps every other native field, and returns the same tracker. The tracked native side does not mention the selected slot, the challenger key or the known-key table. No freshness, nonce, secrecy or whole-run premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService (TrackedNative TrackedState project)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxRomAuth.CtxKey)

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

omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

section Build

/-- The tracked native material/effect dictionary: an eager material demand records its masked reply in the tracker, every World effect keeps the tracker. -/
noncomputable def dictionary : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n)
    (StateT (View n KemSK ProviderState × Tracker n) ProbComp)
  | .inl message => fun before =>
      (fun result => (result.1, (result.2, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
        (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask result.1) before.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup codec route wire sign seed scalar candidate provider message).run
          before.1
  | .inr query => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world (KemSK := KemSK) (ProviderState := ProviderState) query).run before.1

/-- Evaluation of a native source compiler program under the tracked native dictionary; platform state and the private stop are threaded as in the untracked evaluator. -/
noncomputable def evaluateNative {X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X) :
    StateT (TrackedNative n KemSK ProviderState P) ProbComp X := fun before =>
  (fun result => (result.1.1, (((result.1.2, before.1.1.2), result.2.1), result.2.2))) <$>
    (simulateQ (dictionary setup codec route wire sign seed scalar candidate provider) (work.run before.1.1.1)).run (before.1.2, before.2)

omit primitive in
/-- Erasing the tracker from a tracked native dictionary leaf gives the untracked native dictionary leaf. -/
theorem dictionary_erases (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : View n KemSK ProviderState × Tracker n) :
    Prod.map id Prod.fst <$> (dictionary setup codec route wire sign seed scalar candidate provider query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup codec route wire sign seed scalar candidate provider query).run
        before.1 := by
  cases query with
  | inl message =>
    simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary, StateT.run, Functor.map_map,
      Prod.map, id_eq, Prod.mk.eta, id_map']
  | inr query =>
    simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary, StateT.run, Functor.map_map,
      Prod.map, id_eq, Prod.mk.eta, id_map']

omit primitive in
/-- Erasing the tracker from the tracked native evaluator gives the untracked native evaluator for every source compiler program. -/
theorem evaluateNative_erases {X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X)
    (before : TrackedNative n KemSK ProviderState P) :
    Prod.map id Prod.fst <$> (evaluateNative setup codec route wire sign seed scalar candidate provider work).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative setup codec route wire sign seed scalar candidate provider work).run
        before.1 := by
  have erased := map_run_simulateQ_eq_of_query_map_eq
    (dictionary setup codec route wire sign seed scalar candidate provider)
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup codec route wire sign seed scalar candidate provider)
    Prod.fst (dictionary_erases setup codec route wire sign seed scalar candidate provider) (work.run before.1.1.1) (before.1.2, before.2)
  dsimp only [StateT.run] at erased
  simp only [evaluateNative, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative, StateT.run]
  rw [← erased]
  simp only [Functor.map_map]
  rfl

omit primitive in
private theorem world_program {X : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X)
    (before : View n KemSK ProviderState) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world work).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [show (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world query).run before =
      (fun result => (result.1,(before.1,result.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects query).run before.2 from rfl,
      bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (before.1,result.2)

omit primitive in
private theorem effects_tracked {X : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X)
    (before : View n KemSK ProviderState × Tracker n) :
    (simulateQ (dictionary setup codec route wire sign seed scalar candidate provider)
      (simulateQ RegistrationNativePlatformServerFrontendCompiler.embed work)).run before =
      (fun result => (result.1, ((before.1.1, result.2), before.2))) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects work).run before.1.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, RegistrationNativePlatformServerFrontendCompiler.embed]
    rw [show (dictionary setup codec route wire sign seed scalar candidate provider (.inr query)).run before =
      (fun result => (result.1, ((before.1.1, result.2), before.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects query).run before.1.2 by
      simp only [dictionary, StateT.run, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world, Functor.map_map],
      bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 ((before.1.1, result.2), before.2)

omit primitive in
private theorem liftEffects_tracked {X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X)
    (before : TrackedNative n KemSK ProviderState P) :
    (evaluateNative setup codec route wire sign seed scalar candidate provider
      (RegistrationNativePlatformServerFrontendCompiler.liftEffects work)).run before =
      (fun result => (result.1, (((result.2.1, before.1.1.2), (before.1.2.1, result.2.2)), before.2))) <$>
        (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects work).run (before.1.1.1, before.1.2.2) := by
  have tracked := effects_tracked setup codec route wire sign seed scalar candidate provider (work.run before.1.1.1) (before.1.2, before.2)
  dsimp only [StateT.run] at tracked
  simp only [evaluateNative, RegistrationNativePlatformServerFrontendCompiler.liftEffects, evaluate, StateT.run]
  rw [tracked]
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

/-- Every tracked native Server leaf is exactly the original current source frontend compiler under the tracked native dictionary, jointly with the tracker. -/
theorem native_target_source (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : TrackedNative n KemSK ProviderState P) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve query).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve query)).run before := by
  cases query with
  | adHash pending =>
    rw [show RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve (.adHash pending) =
      RegistrationNativePlatformServerFrontendCompiler.liftEffects _ from rfl, liftEffects_tracked]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects, StateT.run, Functor.map_map]
  | pin current =>
    rw [show RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve (.pin current) =
      RegistrationNativePlatformServerFrontendCompiler.liftEffects _ from rfl, liftEffects_tracked]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects, StateT.run, Functor.map_map]
  | reserve =>
    rw [show RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve .reserve =
      RegistrationNativePlatformServerFrontendCompiler.liftEffects _ from rfl, liftEffects_tracked]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects, StateT.run, Functor.map_map]
  | present keyId =>
    rw [show RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve (.present keyId) =
      RegistrationNativePlatformServerFrontendCompiler.liftEffects _ from rfl, liftEffects_tracked]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects, StateT.run, Functor.map_map]
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service,
      RegistrationNativePlatformServerFrontendCompiler.target, RegistrationNativePlatformServerFrontendCompiler.service,
      evaluateNative, StateT.run, bind_apply, lift_apply, simulateQ_bind, simulateQ_spec_query,
      dictionary, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨choice, after⟩
    cases choice with
    | none => rfl
    | some choice =>
      have tracked := liftEffects_tracked setup codec route wire sign seed scalar candidate provider
        (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial choice)
        ((before.1.1, after), RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
          (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask (some choice)) before.2)
      simp only [evaluateNative, RegistrationNativePlatformServerFrontendCompiler.liftEffects, StateT.run] at tracked
      exact tracked.symm

/-- The tracked native Server dictionary composes through every adaptive SDK controller to the source compiler under the tracked native dictionary. -/
theorem native_program_source {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : TrackedNative n KemSK ProviderState P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve) work).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve) work)).run
          before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, native_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rw [native_bind, StateT.run_bind, StateT.run_bind,
      native_target_source setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve query before]
    apply bind_congr
    intro result
    exact ih result.1 result.2

/-- The complete extracted SDK Build program under the tracked native Server dictionary is the source compiler under the tracked native dictionary. -/
theorem native_build_source (handle : Nat) (application : Option (Slice U8))
    (current : RegistrationServerMaterialFrontend.State) (before : TrackedNative n KemSK ProviderState P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve)
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current)).run before =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
          ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current))).run before :=
  native_program_source setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve _ before

variable (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

private theorem controller_program {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller (n := n) (KemSK := KemSK)
      setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work =
      (fun (before : PublicState P × Bool) => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
          ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign
            writer reserve selectedSlot knownKeys placeholder) work).run before))) := by
  induction work using OracleComp.inductionOn with
  | pure answer =>
    funext before
    simp only [simulateQ_pure, StateT.run_pure, pure_apply]
  | query_bind query next ih =>
    funext before
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run, bind_apply]
    rw [show (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller (n := n) (KemSK := KemSK)
        setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query) before =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
            selectedSlot knownKeys placeholder query).run before)) from rfl]
    apply congrArg
    funext result
    exact congrFun (ih result.1) result.2

private theorem evaluate_program {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target (n := n) setup codec route wire sign seed scalar candidate provider
      key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work =
    evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller (n := n) (KemSK := KemSK)
        setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work) := by
  induction work using OracleComp.inductionOn with
  | pure answer => simp only [simulateQ_pure, (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_bind]
    rw [show RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target (n := n) setup codec route wire sign seed scalar candidate provider
      key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query =
      evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller (n := n) (KemSK := KemSK)
          setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query) from rfl]
    congr 1
    funext answer
    exact ih answer

/-- Every reached tracked SDK leaf retains an internally constructed representation of its source in the same masked dictionary; the tracker is arbitrary. -/
theorem query_image (nonces : Slot n → CtxRomAuth.CtxNonce)
    (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) (tracker : Tracker n)
    (result : RegistrationNativePlatformServerFrontendProgram.Spec.Range query × TrackedState n KemSK ProviderState P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target (n := n) setup codec route wire sign seed
      scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run
        (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)))) :
    ∃ after : State n KemSK ProviderState, result.2.2.1 = embed (table selectedSlot key knownKeys nonces) after := by
  obtain ⟨answer, afterLocal, afterSource, afterTracker⟩ := result
  have dropped := RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target_erases setup codec route wire sign seed scalar candidate
    provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query
    (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))
  dsimp only at dropped
  have mapped : (answer, (afterLocal, afterSource)) ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target setup codec
      route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run
        (localState, embed (table selectedSlot key knownKeys nonces) before)) := by
    rw [← dropped, support_map]
    exact ⟨_, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.query_image setup codec route wire sign seed scalar candidate provider key
    keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder nonces query localState before _ mapped

/-- The actual complete warm SDK controller under the tracked warm dictionary and the tracked native Server controller have the same joint law of result, native state and tracker throughout every result path; the representation invariant is derived from the actual execution. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) (tracker : Tracker n) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target (n := n) setup codec route wire sign seed scalar candidate
        provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work).run
          (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native (n := n) setup codec route wire sign seed scalar candidate
        provider keyView failure allocation erased helper writer reserve) work).run
          (project (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))) := by
  induction work using OracleComp.inductionOn generalizing localState before tracker with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.query_source setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces query localState before tracker,
      bind_map_left]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨answer, afterLocal, afterSource, afterTracker⟩ reached
    obtain ⟨after, same⟩ := query_image setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder nonces query localState before tracker
      (answer, afterLocal, afterSource, afterTracker) reached
    dsimp only at same
    subst afterSource
    exact ih answer afterLocal after afterTracker

/-- The actual warm compiler for the extracted complete SDK Build, forwarded into the marked frontend interface and run under the tracked warm dictionary, is the native source compiler under the tracked native dictionary, jointly with the tracker, including all one-use, cancellation and failure paths. -/
theorem build_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (current : RegistrationServerMaterialFrontend.State)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) (tracker : Tracker n) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (fun localBefore => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
          (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
            ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build setup.source keyView failure allocation erased helper sign writer reserve
              selectedSlot knownKeys placeholder handle application current).run localBefore)))).run
          (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)) =
      (evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
          ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current))).run
        (project (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))) := by
  have actual := program_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
    selectedSlot knownKeys placeholder converted length nonces ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current)
    localState before tracker
  rw [evaluate_program, controller_program] at actual
  exact actual.trans (native_program_source setup codec route wire sign seed scalar candidate provider
    keyView failure allocation erased helper writer reserve _ _)

/-- Frontend state of the tracked native Build: the frontend platform state and private stop, the native backend/World/cache view and the tracker. -/
abbrev FrontendState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × (View n KemSK ProviderState × Tracker n)

/-- Frontend state of the actual tracked warm execution: the frontend platform state and private stop, the warm source and the tracker. -/
abbrev FrontendActual (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.Target n KemSK ProviderState

/-- Native projection of the tracked frontend state; the frontend state and the tracker are kept exactly. -/
def frontendProject {mldsa : RegistrationNativeMldsa.Source} (before : FrontendActual n KemSK ProviderState P mldsa) :
    FrontendState n KemSK ProviderState P mldsa :=
  (before.1, (view before.2.1, before.2.2))

/-- Install the Server/control and receipts produced by a tracked native Build into the frontend state, keeping the native view and the tracker. -/
def install {mldsa : RegistrationNativeMldsa.Source} (before : RegistrationNativePublicFrontend.State mldsa)
    (result : (RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State) ×
      TrackedNative n KemSK ProviderState P) :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ((({ before with server := result.1.2, environment := { before.environment with receipts := result.2.1.1.1.1, recordRequests := [] } },
      result.2.1.1.1.2), result.2.1.1.2), (result.2.1.2, result.2.2)))

/-- The tracked native frontend Build: the native source Build compiler under the tracked native dictionary, installed into the frontend state. -/
noncomputable def frontend (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8)) :
    StateT (FrontendState n KemSK ProviderState P mldsa) ProbComp (RustM (Option (U64 × Pqxdh.Bytes))) := fun before =>
  install before.1.1.1 <$>
    (evaluateNative setup codec route wire sign seed scalar candidate provider
      (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
        ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server))).run
      ((((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2.1), before.2.2)

/-- Erasing the tracker from the tracked native frontend Build gives the untracked native frontend Build of the warm source chain. -/
theorem frontend_erases (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8))
    (before : FrontendState n KemSK ProviderState P mldsa) :
    Prod.map id (fun after => (after.1, after.2.1)) <$>
      (frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle application).run
        before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve mldsa handle application).run (before.1, before.2.1) := by
  have dropped := evaluateNative_erases setup codec route wire sign seed scalar candidate provider
    (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server))
    ((((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2.1), before.2.2)
  dsimp only [StateT.run] at dropped
  simp only [frontend, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native, StateT.run]
  rw [← dropped]
  simp only [Functor.map_map]
  rfl

/-- The literal frontend Build callback, forwarded into the marked frontend interface and run under the tracked warm dictionary, updates the same Server/control and receipts, preserves every other native field, platform state, private stop and shared World/cache, and returns the same tracker as the tracked native frontend Build. -/
theorem source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (mldsa : RegistrationNativeMldsa.Source)
    (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) :
    Prod.map id frontendProject <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (fun localBefore => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
          ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) setup mldsa sign keyView failure allocation reserve erased helper writer
            selectedSlot knownKeys placeholder handle application).run localBefore))).run
        (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)) =
      (frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle application).run
        (frontendProject (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))) := by
  have actual := build_source setup codec route wire sign seed scalar candidate provider key
    keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces handle application localState.1.1.server
      (((localState.1.1.environment.receipts, localState.1.2), localState.2)) before tracker
  have observed := congrArg (Functor.map (install localState.1.1)) actual
  simpa only [frontend, install, evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, map_apply, simulateQ_map,
    Functor.map_map, frontendProject, project, Prod.map, id_eq] using observed

/-- The same joint statement for the Build callback of the complete marked frontend handler, as later used by the tracked frontend program. -/
theorem handler_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (reserveRegistration : StateT P ProbComp Bool) (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) :
    Prod.map id frontendProject <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler (n := n)
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
            keyView failure allocation reserveRegistration reserve reserveFrame erased helper writer selectedSlot knownKeys placeholder)
          (.inl (.inr (.build handle application))))).run
        (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)) =
      (frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle application).run
        (frontendProject (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))) :=
  source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys
    placeholder converted length nonces mldsa handle application localState before tracker

end Build

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_target_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_target_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.native_build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.query_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.query_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.FrontendState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.FrontendState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.FrontendActual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.FrontendActual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontendProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontendProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.handler_source
