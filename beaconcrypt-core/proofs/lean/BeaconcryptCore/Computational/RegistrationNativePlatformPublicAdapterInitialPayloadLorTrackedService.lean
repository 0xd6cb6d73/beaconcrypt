-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend
/-! The warm Server service with the private challenge-slot tracker kept. A frontend program is quiet when, forwarded into the marked frontend interface and run under the slot tracker over any lower interpreter, it leaves the tracker unchanged; every image of the stage, original and lower frontend handlers is quiet, because only material-demand replies update the tracker. The tracked native Server service is the native eager demand and publication service that additionally records the masked demand reply in the tracker (while a challenge callback is marked active). The actual warm frontend controller for every Server SDK leaf, run under the tracked warm dictionary, equals this tracked native service jointly with the tracker. This is an exact operational statement on the same execution, with no freshness, nonce or secrecy premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)

section Quiet
variable {n : Nat} {KemSK X Y J : Type}

/-- A frontend program is quiet when its forwarded tracked run over every lower interpreter is the lower run with the tracker unchanged. -/
def Quiet (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) : Prop :=
  ∀ (ι : Type) (base : OracleSpec.{0, 0} ι) (S : Type)
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp base)))
    (before : S × Tracker n),
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (simulateQ lower work).run before.1

/-- Unfolded use of quietness for one lower interpreter and start state. -/
theorem quiet_run {work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X}
    (quiet : Quiet work) {ι : Type} {base : OracleSpec.{0, 0} ι} {S : Type}
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp base)))
    (before : S × Tracker n) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (simulateQ lower work).run before.1 :=
  quiet ι base S lower before

/-- A pure program is quiet. -/
theorem quiet_pure (value : X) :
    Quiet (pure value : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) := by
  intro ι base S lower before
  simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- Quietness is closed under sequencing. -/
theorem quiet_bind (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (next : X → OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) Y)
    (first : Quiet work) (rest : ∀ value, Quiet (next value)) : Quiet (work >>= next) := by
  intro ι base S lower before
  simp only [simulateQ_bind, StateT.run_bind, first ι base S lower before, bind_map_left, map_bind]
  apply bind_congr
  intro result
  exact rest result.1 ι base S lower (result.2, before.2)

/-- Mapping a quiet program keeps it quiet. -/
theorem quiet_map (observe : X → Y) (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (quiet : Quiet work) : Quiet (observe <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact quiet_bind _ _ quiet fun value => quiet_pure (observe value)

/-- A single query whose reply never changes the tracker is quiet. -/
theorem quiet_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (free : ∀ answer before, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query answer before = before) :
    Quiet ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).query query :
      OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _) := by
  intro ι base S lower before
  simp only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, free]

/-- Simulating any program through quiet query handlers is quiet. -/
theorem quiet_simulateQ {spec : OracleSpec.{0, 0} J}
    (handler : QueryImpl spec (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)))
    (quiet : ∀ query, Quiet (handler query)) (work : OracleComp spec X) : Quiet (simulateQ handler work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using quiet_pure value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact quiet_bind _ _ (quiet query) ih

private theorem world_quiet (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world (KemSK := KemSK) query) :=
  quiet_query _ fun _ _ => rfl

private theorem ctx_quiet (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx (n := n) (KemSK := KemSK) query) :=
  quiet_query _ fun _ _ => rfl

/-- Every staged record/environment effect and CTX query of the frontend is quiet. -/
theorem stage_quiet (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK) query) := by
  cases query with
  | inl effect => exact quiet_simulateQ _ world_quiet _
  | inr query => exact ctx_quiet query

/-- Every staged program image is quiet. -/
theorem stage_program_quiet (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    Quiet (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work) :=
  quiet_simulateQ _ stage_quiet work

/-- The staged part of the Server compiler, routed through the frontend Server handler, is quiet. -/
theorem server_stage_quiet (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    Quiet (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (KemSK := KemSK))
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work)) := by
  rw [← QueryImpl.simulateQ_compose]
  apply quiet_simulateQ
  intro query
  simpa only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server] using stage_quiet query

/-- Every original nonmaterial frontend controller query is quiet. -/
theorem original_quiet (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original query) := by
  rcases query with (message | ((message | common) | query)) | query
  all_goals first
    | exact quiet_pure _
    | exact quiet_query _ fun _ _ => rfl

/-- Every original nonmaterial frontend program image is quiet. -/
theorem original_program_quiet (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) X) :
    Quiet (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original work) :=
  quiet_simulateQ _ original_quiet work

/-- Every lowered public frontend query, including coins, is quiet. -/
theorem lower_quiet (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower query) := by
  cases query with
  | inl query => exact original_quiet query
  | inr coin => exact quiet_simulateQ _ world_quiet _

/-- Every lowered public frontend program image is quiet. -/
theorem lower_program_quiet (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X) :
    Quiet (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work) :=
  quiet_simulateQ _ lower_quiet work

variable {ι : Type} {base : OracleSpec ι}

/-- Every Finish prefix query (owner-local, common and routed KEM messages) is quiet. -/
theorem lowerPrefix_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup scalar query) := by
  rcases query with ⟨(message | ((message | common) | kem)), excluded⟩
  · cases scalar with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      exact original_quiet _
    | some scalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      split
      · exact quiet_pure _
      · exact original_quiet _
  · exact (excluded trivial).elim
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    exact original_quiet _
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    exact quiet_simulateQ _ (fun routed => original_quiet (.inl (.inr (.inr routed)))) _

end Quiet

section Service
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)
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
variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Native Server state together with the private challenge-slot tracker. -/
abbrev TrackedNative (n : Nat) (KemSK ProviderState P : Type) := NativeState n KemSK ProviderState P × Tracker n

/-- The native eager demand and publication service, additionally recording the masked demand reply in the tracker. -/
noncomputable def service (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) :
    StateT (TrackedNative n KemSK ProviderState P) ProbComp
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := fun before => do
  let found ← (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand
    setup codec route wire sign seed scalar candidate provider message).run before.1.2
  match found.1 with
  | none => pure (.ok (.Err control), ((before.1.1, found.2),
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
        (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask found.1) before.2))
  | some selected =>
    (fun result => (result.1, (((result.2.1, before.1.1.2), (found.2.1, result.2.2)),
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
        (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask found.1) before.2))) <$>
      (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
        (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial selected)).run
          (before.1.1.1, found.2.2)

/-- Erasing the tracker from the tracked native service gives exactly the untracked native service. -/
theorem service_erases (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (before : TrackedNative n KemSK ProviderState P) :
    Prod.map id Prod.fst <$>
      (service setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service
        setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message).run before.1 := by
  simp only [service, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service, StateT.run, map_bind]
  apply bind_congr
  rintro ⟨selected, after⟩
  cases selected with
  | none => simp only [map_pure, Prod.map, id_eq]
  | some selected => simp only [Functor.map_map, Prod.map, id_eq]

/-- The tracked native Server dictionary: the effect leaves keep the tracker, the service leaf records the masked demand reply. -/
noncomputable def native (reserve : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformServerFrontendProgram.Spec (StateT (TrackedNative n KemSK ProviderState P) ProbComp)
  | .adHash pending => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve (.adHash pending)).run before.1
  | .pin current => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve (.pin current)).run before.1
  | .reserve => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve .reserve).run before.1
  | .present keyId => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve (.present keyId)).run before.1
  | .service control initial message =>
      service setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message

/-- Erasing the tracker from every tracked native Server leaf gives the untracked native Server leaf. -/
theorem native_erases (reserve : StateT P ProbComp Bool) (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : TrackedNative n KemSK ProviderState P) :
    Prod.map id Prod.fst <$>
      (native setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve query).run before.1 := by
  cases query with
  | adHash pending => simp only [native, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']
  | pin current => simp only [native, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']
  | reserve => simp only [native, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']
  | present keyId => simp only [native, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']
  | service control initial message =>
    exact service_erases setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer
      control initial message before

omit primitive in
private theorem backend_normal (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : Source n KemSK ProviderState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider query).run before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual,
    StateT.run, Functor.map_map, Prod.map, id_eq, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
  rfl

omit primitive in
private theorem mask_restore (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask
      (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice) = choice := by
  cases choice <;> rfl

omit primitive in
private theorem demand_tracked (message : RegistrationNativeRelatedFamily.Message) (before : Source n KemSK ProviderState)
    (tracker : Tracker n) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (KemSK := KemSK))
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).query (.inl message) :
            OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) _)))).run (before, tracker) =
      (fun result => (result.1, (result.2, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture result.1 tracker))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider
          (.inr message)).run before := by
  simp only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate,
    StateT.run]
  rfl

private theorem service_run (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial) (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (localState : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) setup.source keyView failure allocation erased helper sign writer
      reserve selectedSlot knownKeys placeholder) (.service control initial message)).run localState =
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).query (.inl message) :
        OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) _) >>= fun choice =>
        match choice with
        | none => pure (.ok (.Err control), localState)
        | some choice => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage
            ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source keyView failure allocation erased helper sign writer
              selectedSlot knownKeys control initial placeholder choice).run localState) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  apply bind_congr
  intro choice
  cases choice <;> rfl

private theorem service_apply (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (before : TrackedNative n KemSK ProviderState P) :
    (service setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand
        setup codec route wire sign seed scalar candidate provider message).run before.1.2 >>= fun found =>
      match found.1 with
      | none => pure (.ok (.Err control), ((before.1.1, found.2),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
        (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask found.1) before.2))
      | some selected =>
        (fun result => (result.1, (((result.2.1, before.1.1.2), (found.2.1, result.2.2)),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
            (Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask found.1) before.2))) <$>
          (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
            (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial selected)).run
              (before.1.1.1, found.2.2) := rfl

omit primitive in
private theorem server_stage_eq {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (KemSK := KemSK))
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server]

/-- The literal warm eager material request and following source publication/install service, run under the tracked warm dictionary, is the tracked native service jointly with the challenge-slot tracker, without a successful demand or freshness premise. -/
theorem service_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (placeholder : ratchet.RatchetMaterial)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (localState : PublicState P × Bool)
    (before : State n KemSK ProviderState) (tracker : Tracker n) :
    (fun result => (result.1.1, ((result.1.2, view result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
            (((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
              selectedSlot knownKeys placeholder) (.service control initial message)).run localState)))).run
                (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (service setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message).run
        ((localState, view (embed (table selectedSlot key knownKeys nonces) before)), tracker) := by
  have demanded := RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand_source
    setup codec route wire sign seed scalar candidate provider message (embed (table selectedSlot key knownKeys nonces) before)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand
    setup codec route wire sign seed scalar candidate provider selectedSlot key knownKeys nonces message before] at demanded
  rw [← backend_normal] at demanded
  rw [service_run]
  simp only [simulateQ_bind, StateT.run_bind, demand_tracked, map_bind]
  rw [← backend_normal, service_apply, ← demanded]
  simp only [bind_map_left]
  apply bind_congr
  rintro ⟨choice, after⟩
  cases choice with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq, Option.map_none]
  | some choice =>
    simp only [Prod.map, id_eq, Option.map_some, mask_restore]
    rw [show RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key =
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key) from rfl,
      quiet_run (server_stage_quiet _), server_stage_eq]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native
      setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer
      converted length selectedSlot knownKeys control initial placeholder choice localState after
    have mapped := congrArg (Functor.map (fun result => (result.1,
      (result.2, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture (some choice) tracker)))) actual
    simp only [Functor.map_map] at mapped ⊢
    exact mapped

/-- Frontend Server-controller state with the tracked warm source and its tracker. -/
abbrev TrackedState (n : Nat) (KemSK ProviderState P : Type) :=
  (PublicState P × Bool) × RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.Target n KemSK ProviderState

/-- Native projection of the tracked frontend state; the tracker is kept exactly. -/
def project (before : TrackedState n KemSK ProviderState P) : TrackedNative n KemSK ProviderState P :=
  ((before.1, view before.2.1), before.2.2)

variable (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial)

/-- The actual masked Server SDK controller, forwarded into the marked frontend interface. -/
noncomputable def controller (query : RegistrationNativePlatformServerFrontendProgram.Request) :
    StateT (PublicState P × Bool) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK))
      (RegistrationNativePlatformServerFrontendProgram.Spec.Range query) := fun before =>
  simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
    ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller (n := n) (KemSK := KemSK)
      setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run before)

/-- The actual Server SDK leaf evaluated under the tracked warm dictionary. -/
noncomputable def target (query : RegistrationNativePlatformServerFrontendProgram.Request) :
    StateT (TrackedState n KemSK ProviderState P) ProbComp (RegistrationNativePlatformServerFrontendProgram.Spec.Range query) :=
  evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
    (controller setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query)

omit primitive in
private theorem untracked_forward {S X : Type}
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work) = simulateQ lower work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked]

/-- Erasing the tracker from the tracked Server SDK leaf gives the untracked warm Server SDK leaf. -/
theorem target_erases (query : RegistrationNativePlatformServerFrontendProgram.Request) (before : TrackedState n KemSK ProviderState P) :
    Prod.map id (fun after => (after.1, after.2.1)) <$>
      (target setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target setup codec route wire sign seed scalar candidate provider key
        keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run (before.1, before.2.1) := by
  have erased := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
      ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller (n := n) (KemSK := KemSK)
        setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run before.1)) before.2
  rw [untracked_forward] at erased
  simp only [StateT.run] at erased
  simp only [target, RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target, evaluate, controller, StateT.run,
    Functor.map_map]
  rw [← erased, Functor.map_map]
  rfl

private theorem target_quiet (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (quiet : ∀ localState, Quiet ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller (n := n) (KemSK := KemSK)
      setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run localState))
    (localState : PublicState P × Bool) (current : Source n KemSK ProviderState) (tracker : Tracker n) :
    (target setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder query).run (localState, (current, tracker)) =
      (fun result => (result.1, (result.2.1, (result.2.2, tracker)))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target setup codec route wire sign seed scalar candidate provider key
          keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder query).run (localState, current) := by
  simp only [target, RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target, evaluate, controller, StateT.run]
  rw [show RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key =
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key) from rfl]
  have silent := quiet_run (quiet localState)
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    (current, tracker)
  simp only [StateT.run] at silent
  rw [silent]
  simp only [Functor.map_map]

private theorem present_quiet (keyId : U64) (localState : PublicState P × Bool) :
    Quiet ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller (n := n) (KemSK := KemSK)
      setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder (.present keyId)).run localState) := by
  show Quiet (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
    ((StateT.lift ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).query (.inr (.inl (.inr (.peerPresent keyId)))) :
      OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) Bool) :
        StateT (PublicState P × Bool) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n)) Bool).run localState))
  rw [StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
  exact quiet_bind _ _ (stage_quiet (.inl (.inr (.peerPresent keyId)))) (fun _ => by rw [simulateQ_pure]; exact quiet_pure _)

/-- All five literal compiled Server SDK leaves, run under the tracked warm dictionary, have the tracked native effect/demand service jointly with the challenge-slot tracker, without success, nonce or whole-run premises. -/
theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) (tracker : Tracker n) :
    Prod.map id project <$>
      (target setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder query).run (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker)) =
      (native setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve query).run
        (project (localState, (embed (table selectedSlot key knownKeys nonces) before, tracker))) := by
  cases query with
  | service control initial message =>
    have actual := service_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer
      converted length reserve selectedSlot knownKeys nonces placeholder control initial message localState before tracker
    simp only [StateT.run] at actual
    simp only [target, evaluate, controller, RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller, StateT.run,
      Functor.map_map]
    exact actual
  | adHash pending =>
    rw [target_quiet setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder (.adHash pending) (fun _ => server_stage_quiet _)]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source setup codec route wire sign seed scalar candidate
      provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces (.adHash pending) localState before
    have mapped := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) actual
    simp only [Functor.map_map] at mapped ⊢
    exact mapped
  | pin current =>
    rw [target_quiet setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder (.pin current) (fun _ => server_stage_quiet _)]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source setup codec route wire sign seed scalar candidate
      provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces (.pin current) localState before
    have mapped := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) actual
    simp only [Functor.map_map] at mapped ⊢
    exact mapped
  | reserve =>
    rw [target_quiet setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder .reserve (fun _ => server_stage_quiet _)]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source setup codec route wire sign seed scalar candidate
      provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces .reserve localState before
    have mapped := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) actual
    simp only [Functor.map_map] at mapped ⊢
    exact mapped
  | present keyId =>
    rw [target_quiet setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
      selectedSlot knownKeys placeholder (.present keyId)
      (present_quiet setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder keyId)]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.query_source setup codec route wire sign seed scalar candidate
      provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces (.present keyId) localState before
    have mapped := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) actual
    simp only [Functor.map_map] at mapped ⊢
    exact mapped

end Service

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.Quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.Quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_simulateQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.quiet_simulateQ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.stage_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.stage_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.stage_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.stage_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.server_stage_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.server_stage_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.original_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.original_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.original_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.original_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lower_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lower_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lower_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lower_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lowerPrefix_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.lowerPrefix_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.TrackedNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.TrackedNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.native_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.service_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.TrackedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.TrackedState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.controller

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.target_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.query_source
