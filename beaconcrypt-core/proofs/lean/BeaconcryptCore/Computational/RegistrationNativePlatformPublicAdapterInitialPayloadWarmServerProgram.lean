-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries

/-! The same actual warm dictionary implements every source SDK leaf. Its same-run embedding is maintained internally; the native projection retains all local platform, provider/backend, World and common cache coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram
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

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries (ActualState project target controller)

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

omit primitive in
private theorem bind_apply {M : Type → Type} [Monad M] {S X Y : Type}
    (work : StateT S M X) (next : X → StateT S M Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

omit primitive in
private theorem pure_apply {M : Type → Type} [Monad M] {S X : Type} (answer : X) (before : S) :
    (pure answer : StateT S M X) before = pure (answer,before) := rfl

private theorem controller_program {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    simulateQ (controller (n := n) setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work =
      (fun (before : PublicState P × Bool) => simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
          selectedSlot knownKeys placeholder) work).run before)) := by
  induction work using OracleComp.inductionOn with
  | pure answer =>
    funext before
    simp only [simulateQ_pure, StateT.run_pure, pure_apply]
  | query_bind query next ih =>
    funext before
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run, bind_apply]
    rw [show (controller (n := n) setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query) before =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
          selectedSlot knownKeys placeholder query).run before) from rfl]
    apply congrArg
    funext result
    exact congrFun (ih result.1) result.2

private theorem evaluate_program {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    simulateQ (target (n := n) setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder) work =
    evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ (controller (n := n) setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder) work) := by
  induction work using OracleComp.inductionOn with
  | pure answer => simp only [simulateQ_pure, (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_bind]
    rw [show target (n := n) setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder query =
      evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (controller (n := n) setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query) from rfl]
    congr 1
    funext answer
    exact ih answer

/-- Every reached SDK leaf retains an internally constructed representation in the very same masked dictionary. -/
theorem query_image (nonces : Slot n → CtxNonce)
    (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState)
    (result : RegistrationNativePlatformServerFrontendProgram.Spec.Range query × ActualState n KemSK ProviderState P)
    (supported : result ∈ support ((target (n := n) setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder query).run (localState,embed (table selectedSlot key knownKeys nonces) before))) :
    ∃ after : State n KemSK ProviderState, result.2.2 = embed (table selectedSlot key knownKeys nonces) after := by
  simp only [target, evaluate, StateT.run, support_map] at supported
  obtain ⟨raw, rawSupported, same⟩ := supported
  obtain ⟨represented, _, representedEq⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage.program
    setup codec route wire sign seed scalar candidate provider (table selectedSlot key knownKeys nonces) key
    ((controller (n := n) setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run localState)
    before raw rawSupported
  refine ⟨represented.2, ?_⟩
  rw [← same, representedEq]

/-- The actual complete warm SDK controller and the original native controller use the same adaptive state throughout every result path. The representation invariant is derived from actual execution, rather than supplied by a caller. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (simulateQ (target (n := n) setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder) work).run (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target (n := n) setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve) work).run (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  induction work using OracleComp.inductionOn generalizing localState before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces query localState before,
      bind_map_left]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨answer, afterLocal, afterSource⟩ reached
    obtain ⟨after, same⟩ := query_image setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder nonces query localState before
      (answer,afterLocal,afterSource) reached
    dsimp only at same
    subst afterSource
    exact ih answer afterLocal after

/-- The actual warm compiler for the extracted complete SDK Build is the original native source compiler under the same real material/effect dictionary, including all one-use, cancellation and failure paths. -/
theorem build_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (current : RegistrationServerMaterialFrontend.State)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (fun localBefore => simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build setup.source keyView failure allocation erased helper sign writer reserve
            selectedSlot knownKeys placeholder handle application current).run localBefore))).run
          (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative setup codec route wire sign seed scalar candidate provider
        (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
          ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current))).run
        (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  have actual := program_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
    selectedSlot knownKeys placeholder converted length nonces ((RegistrationNativePlatformServerFrontendProgram.program handle application).run current) localState before
  rw [evaluate_program, controller_program] at actual
  exact actual.trans (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source setup codec route wire sign seed scalar candidate provider
    keyView failure allocation erased helper writer reserve _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.query_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.query_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.build_source
