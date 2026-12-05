-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditObservers
import BeaconcryptCore.Computational.RegistrationNativeG3SeedTableCompletion

/-! Replay of actual successful hidden-install replies derives the observed handle-slot map without changing any World query or continuation. The same trace matches the original protocol slot observation and lifts through the actual guarded record view and eager seed-table law. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface
open PqxdhRecordLiftProtocol (Control installServer installBeacon resolve markUsed BeaconReady capability effects handler)
open PqxdhRecordLiftIdeal (handleSlot peerSlot ownerSlot)
open PqxdhRecordLiftWorldCompiler (StoredKernel Phase Server Peer)
open Classical
variable {n : Nat}

private theorem install_server_known_slots (keyId : Std.U64) (binding : PeerBinding)
    (kernel : ConcreteRatchetKernel) (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installServer keyId binding (.known kernel)).run before)) :
    ∀ handle, handleSlot result.2 handle = handleSlot before handle := by
  cases serverFound : before.server with
  | none =>
    simp only [installServer, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl
  | some server =>
    simp only [installServer, StateT.run, serverFound] at reached
    split at reached
    · rename_i admitted
      simp only [resolve, pure_bind, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      intro handle
      cases handle with
      | peer other =>
        by_cases same : other = keyId
        · subst other
          simp [handleSlot, peerSlot, StoredKernel.origin, serverFound, admitted.1]
        · simp [handleSlot, peerSlot, StoredKernel.origin, serverFound, same]
      | owner other => rfl
    · simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun _ => rfl

private theorem install_beacon_known_slots (owner : Nat) (shell : BeaconShell)
    (kernel : ConcreteRatchetKernel) (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installBeacon owner shell (.known kernel)).run before)) :
    ∀ handle, handleSlot result.2 handle = handleSlot before handle := by
  simp only [installBeacon, StateT.run] at reached
  split at reached
  · rename_i admitted
    have ready : before.owners[owner]? = some (.inactive .initSent) := admitted.1
    obtain ⟨ownerBound, ownerPhase⟩ := List.getElem?_eq_some_iff.mp ready
    simp only [resolve, pure_bind, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle
    cases handle with
    | peer keyId => rfl
    | owner other =>
      by_cases same : other = owner
      · subst other
        simp [handleSlot, ownerSlot, Phase.origin, StoredKernel.origin, ownerBound, ownerPhase]
      · simp [handleSlot, ownerSlot, Ne.symm same]
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl

/-- Replay the actual hidden installation metadata from the original query and its actual reply. Every refusal and caller-known installation keeps the old map. -/
def slotUpdate (query : (WorldSpec n).Domain) (reply : (WorldSpec n).Range query)
    (before : PqxdhDeploymentInterface.Handle → Option (Slot n)) :
    PqxdhDeploymentInterface.Handle → Option (Slot n) :=
  match query, reply with
  | .inr (.inl (.inr (.installServer keyId _ (.hidden slot)))), true =>
      fun handle => if handle = .peer keyId then some slot else before handle
  | .inr (.inl (.inr (.installBeacon owner _ (.hidden slot)))), true =>
      fun handle => if handle = .owner owner then some slot else before handle
  | _, _ => before

private theorem capability_slot_update (query : (CapabilitySpec n).Domain)
    (before : Control n) (result : (CapabilitySpec n).Range query × Control n)
    (reached : result ∈ support ((capability query).run before)) :
    ∀ handle, handleSlot result.2 handle =
      slotUpdate (.inr (.inl (.inr query))) result.1 (handleSlot before) handle := by
  cases query with
  | peerPresent keyId =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl
  | ownerPresent owner =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl
  | appendOwner pin roots phase =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle
    cases handle with
    | peer keyId => rfl
    | owner other =>
      simp only [slotUpdate, handleSlot, ownerSlot, List.getElem?_append]
      split
      · rfl
      · rename_i beyond
        have absent : before.owners[other]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt beyond)
        cases distance : other - before.owners.length <;> simp [Phase.origin, absent]
  | advanceOwner owner phase =>
    cases found : before.owners[owner]? with
    | none =>
      simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun _ => rfl
    | some current =>
      cases current with
      | established shell stored =>
        simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
        cases reached
        exact fun _ => rfl
      | inactive old =>
        simp only [capability, StateT.run, found] at reached
        split at reached
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          cases reached
          intro handle
          cases handle with
          | peer keyId => rfl
          | owner other =>
            by_cases same : other = owner
            · subst other
              obtain ⟨bound, actual⟩ := List.getElem?_eq_some_iff.mp found
              simp [slotUpdate, handleSlot, ownerSlot, Phase.origin, bound, actual]
            · simp [slotUpdate, handleSlot, ownerSlot, Ne.symm same]
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          cases reached
          exact fun _ => rfl
  | installServer keyId binding reference =>
    cases reference with
    | known kernel => exact install_server_known_slots keyId binding kernel before result reached
    | hidden slot =>
      intro handle
      have actual := install_server_slots keyId binding slot before result reached handle
      cases returned : result.1 <;> simpa only [slotUpdate, returned, Bool.false_eq_true, reduceIte] using actual
  | installBeacon owner shell reference =>
    cases reference with
    | known kernel => exact install_beacon_known_slots owner shell kernel before result reached
    | hidden slot =>
      intro handle
      have actual := install_beacon_slots owner shell slot before result reached handle
      cases returned : result.1 <;> simpa only [slotUpdate, returned, Bool.false_eq_true, reduceIte] using actual
  | hash bytes =>
    simp only [capability, StateT.run_lift, bind_pure_comp, support_map] at reached
    obtain ⟨_, _, found⟩ := reached
    cases found
    exact fun _ => rfl

private theorem effects_slot_update (query : (EnvEffects n).Domain)
    (before : Control n) (result : (EnvEffects n).Range query × Control n)
    (reached : result ∈ support ((effects query).run before)) :
    ∀ handle, handleSlot result.2 handle = slotUpdate (.inr (.inl query)) result.1 (handleSlot before) handle := by
  cases query with
  | inl coin =>
    change result ∈ support (do
      let _ ← OracleComp.lift ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.charge (effectKind (.inl coin))))
      let value ← OracleComp.lift ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.coin coin))
      pure (value, before)) at reached
    obtain ⟨_, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
    obtain ⟨_, _, found⟩ := OracleComp.mem_support_bind_peel _ _ tail
    simp only [support_pure, Set.mem_singleton_iff] at found
    cases found
    exact fun _ => rfl
  | inr request =>
    change result ∈ support (do
      let _ ← OracleComp.lift ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.charge (effectKind (.inr request))))
      (capability request).run before) at reached
    obtain ⟨_, _, found⟩ := OracleComp.mem_support_bind_peel _ _ reached
    exact capability_slot_update request before result found

private theorem initialize_slot_map
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (before : Control n) (result : Unit × Control n)
    (reached : result ∈ support ((PqxdhRecordLiftProtocol.initializeServer created).run before)) :
    ∀ handle, handleSlot result.2 handle = handleSlot before handle := by
  cases found : before.server with
  | some server =>
    simp only [PqxdhRecordLiftProtocol.initializeServer, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl
  | none =>
    simp only [PqxdhRecordLiftProtocol.initializeServer, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle
    cases handle with
    | owner index => rfl
    | peer keyId =>
      simp only [handleSlot, peerSlot, found, Option.bind_none, Option.bind_some, Server.fromKnown]
      cases peer : (PqxdhRecordLiftWorld.importedServer created).records.server.peers keyId <;>
        simp [Peer.fromKnown, StoredKernel.origin]

/-- Every actual World query updates the complete slot map solely through its own installation reply; record, administration, hash and coin calls retain it. -/
theorem handler_slot_update (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : Control n) (result : (WorldSpec n).Range query × Control n)
    (reached : result ∈ support ((handler decode route query).run before)) :
    ∀ handle, handleSlot result.2 handle = slotUpdate query result.1 (handleSlot before) handle := by
  rcases query with created | (query | record)
  · exact initialize_slot_map created before result reached
  · exact effects_slot_update query before result reached
  · rcases record with server | ⟨owner, beacon⟩
    · rcases server with query | raw
      · exact server_step_slots decode route (.inl query) before result reached
      · exact server_step_slots decode route (.inr raw) before result reached
    · rcases beacon with query | raw
      · exact beacon_step_slots decode owner (.inl query) before result reached
      · exact beacon_step_slots decode owner (.inr raw) before result reached

private noncomputable def slotTraceQuery (query : (WorldSpec n).Domain) :
    StateT (PqxdhDeploymentInterface.Handle → Option (Slot n)) (OracleComp (WorldSpec n)) ((WorldSpec n).Range query) :=
  fun before => do
    let reply ← (WorldSpec n).query query
    pure (reply, slotUpdate query reply before)

private theorem slotTraceQuery_run (query : (WorldSpec n).Domain)
    (before : PqxdhDeploymentInterface.Handle → Option (Slot n)) :
    (slotTraceQuery query).run before = (do
      let reply ← OracleComp.lift ((WorldSpec n).query query)
      pure (reply, slotUpdate query reply before)) := rfl

/-- The private trace records only the actual installation replies and does not change any original World query or client continuation. -/
noncomputable def slotTrace {α : Type} (work : OracleComp (WorldSpec n) α) :
    StateT (PqxdhDeploymentInterface.Handle → Option (Slot n)) (OracleComp (WorldSpec n)) α :=
  simulateQ slotTraceQuery work

/-- Forgetting the derived metadata is the literal original World program. -/
theorem slot_trace_erase {α : Type} (work : OracleComp (WorldSpec n) α)
    (before : PqxdhDeploymentInterface.Handle → Option (Slot n)) :
    Prod.fst <$> (slotTrace work).run before = work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [slotTrace, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotTraceQuery_run,
      map_bind, bind_assoc, pure_bind]
    exact bind_congr fun reply => ih reply (slotUpdate query reply before)

/-- On every actual supported protocol execution the derived trace is exactly the stored handle-to-slot map. -/
theorem slot_trace_agrees {α : Type} (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) α) (before : Control n)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) (initial : slots = handleSlot before)
    (result : (α × (PqxdhDeploymentInterface.Handle → Option (Slot n))) × Control n)
    (reached : result ∈ support ((simulateQ (handler decode route) ((slotTrace work).run slots)).run before)) :
    result.1.2 = handleSlot result.2 := by
  induction work using OracleComp.inductionOn generalizing slots before result with
  | pure value =>
    simp only [slotTrace, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact initial
  | query_bind query next ih =>
    change result ∈ support ((simulateQ (handler decode route) (do
      let reply ← OracleComp.lift ((WorldSpec n).query query)
      (slotTrace (next reply)).run (slotUpdate query reply slots))).run before) at reached
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨step, called, tail⟩ := reached
    apply ih step.1 step.2 (slotUpdate query step.1 slots) _ result tail
    funext handle
    simpa only [initial] using (handler_slot_update decode route query before step called handle).symm

/-- The same trace agreement survives any actual private service implementation and its reached private state. -/
theorem slot_trace_service_agrees {α S : Type}
    (service : QueryImpl (PqxdhRecordLiftProtocol.ServiceSpec n) (StateT S ProbComp))
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) α) (before : Control n)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) (initial : slots = handleSlot before)
    (secret : S)
    (result : ((α × (PqxdhDeploymentInterface.Handle → Option (Slot n))) × Control n) × S)
    (reached : result ∈ support ((simulateQ service
      ((simulateQ (handler decode route) ((slotTrace work).run slots)).run before)).run secret)) :
    result.1.1.2 = handleSlot result.1.2 := by
  have projected : result.1 ∈ support ((simulateQ service
      ((simulateQ (handler decode route) ((slotTrace work).run slots)).run before)).run' secret) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨result, reached, rfl⟩
  exact slot_trace_agrees decode route work before slots initial result.1
    (OracleComp.support_simulateQ_run'_subset service _ secret projected)

private theorem refused_slot_update (query : (WorldSpec n).Domain) (shell : CborRecordWorldClient.Shell)
    (reply : (WorldSpec n).Range query) (refused : CborRecordWorldClient.refusal query shell = some reply)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) : slotUpdate query reply slots = slots := by
  rcases query with created | (effect | record)
  · simp only [CborRecordWorldClient.refusal, reduceCtorEq] at refused
  · simp only [CborRecordWorldClient.refusal, reduceCtorEq] at refused
  · rfl

private theorem cbor_handler_run (query : (WorldSpec n).Domain) (shell : CborRecordWorldClient.Shell) :
    (CborRecordWorldClient.handler query).run shell =
      match CborRecordWorldClient.refusal query shell with
      | some reply => pure (reply, shell)
      | none => CborRecordWorldClient.forward query shell := rfl

/-- The real CBOR filter and the private slot trace commute. Its only early refusals are record sends, which cannot change installation metadata. -/
theorem slot_trace_client {α : Type} (work : OracleComp (WorldSpec n) α)
    (shell : CborRecordWorldClient.Shell) (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) :
    (slotTrace (CborRecordWorldClient.client work shell)).run slots =
      CborRecordWorldClient.client ((slotTrace work).run slots) shell := by
  induction work using OracleComp.inductionOn generalizing shell slots with
  | pure value => rfl
  | query_bind query next ih =>
    cases refused : CborRecordWorldClient.refusal query shell with
    | some reply =>
      simp only [CborRecordWorldClient.client, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        cbor_handler_run, refused, pure_bind,
        slotTrace, slotTraceQuery_run, simulateQ_pure, StateT.run_pure, simulateQ_map, StateT.run_map,
        refused_slot_update query shell reply refused slots]
      simpa only [CborRecordWorldClient.client, slotTrace, simulateQ_map, StateT.run_map] using ih reply shell slots
    | none =>
      simp only [CborRecordWorldClient.client, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        cbor_handler_run, refused, CborRecordWorldClient.forward,
        slotTrace, slotTraceQuery_run, simulateQ_map, StateT.run_map, map_bind,
        bind_map_left, bind_assoc, pure_bind]
      apply bind_congr
      intro reply
      simpa only [CborRecordWorldClient.client, slotTrace, simulateQ_map, StateT.run_map] using
        ih reply (CborRecordWorldClient.next query reply shell) (slotUpdate query reply slots)

/-- Observing the actual stored slot map is exactly observing the derived metadata in the same open protocol run. -/
theorem slot_trace_observe {α β : Type} (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) α) (before : Control n)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) (initial : slots = handleSlot before)
    (observe : α → (PqxdhDeploymentInterface.Handle → Option (Slot n)) → β) :
    (fun result => observe result.1 (handleSlot result.2)) <$>
        (simulateQ (handler decode route) work).run before =
      (fun result => observe result.1.1 result.1.2) <$>
        (simulateQ (handler decode route) ((slotTrace work).run slots)).run before := by
  have erased := congrArg (fun job => (simulateQ (handler decode route) job).run before)
    (slot_trace_erase work slots)
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, Functor.map_map]
  simp only [← bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro result reached
  rw [slot_trace_agrees decode route work before slots initial result reached]

/-- The same observation identity holds after every concrete private interpreter, with its original effects and reached state retained. -/
theorem slot_trace_observe_service {α β S : Type}
    (service : QueryImpl (PqxdhRecordLiftProtocol.ServiceSpec n) (StateT S ProbComp))
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) α) (before : Control n)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) (initial : slots = handleSlot before)
    (secret : S) (observe : α → (PqxdhDeploymentInterface.Handle → Option (Slot n)) → β) :
    (fun result => observe result.1.1 (handleSlot result.1.2)) <$>
        (simulateQ service ((simulateQ (handler decode route) work).run before)).run secret =
      (fun result => observe result.1.1.1 result.1.1.2) <$>
        (simulateQ service ((simulateQ (handler decode route) ((slotTrace work).run slots)).run before)).run secret := by
  have actual := congrArg (fun job => Prod.fst <$> (simulateQ service job).run secret)
    (slot_trace_observe decode route work before slots initial observe)
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using actual

/-- A canonical view of the same original outcome and derived slots. Slot-reading observers ignore its unused produced-frame and raw-counter coordinates. -/
def slotTraceView {E Value : Type}
    (result : RegistrationNativeEntropyRun.Outcome E Value ×
      (PqxdhDeploymentInterface.Handle → Option (Slot n))) : RegistrationNativeRecordPackage.View n E Value :=
  ⟨result.1, [], PqxdhRecordLiftProtocol.rawCounters (PqxdhRecordLiftProtocol.initialControl (n := n)), result.2⟩

private theorem erase_cursor_execution {α S Reader Response : Type}
    (service : QueryImpl (PqxdhRecordLiftProtocol.ServiceSpec n) (StateT S ProbComp))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) α) (shell : CborRecordWorldClient.Shell) (control : Control n) (secret : S) :
    (simulateQ service ((simulateQ (handler codec.frameRead route)
      (CborRecordWorldClient.client work shell)).run control)).run secret =
      (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
        CborRawRecordOriginFlatten.interpret service codec route work shell control secret := by
  simp only [CborRecordWorldClient.client, simulateQ_map, StateT.run_map, CborRawRecordOriginFlatten.interpret]

/-- Slot-reading observations of the real record view are exactly observations of the original guarded World run with the derived slot trace. No private-state observation or execution premise is added. -/
theorem real_slot_trace {ι KemSK Reader Response E Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome E Value))
    (handles : Value × RegistrationNativeLedger.State → PqxdhDeploymentInterface.Handle → Prop)
    (observe : RegistrationNativeRecordPackage.View n E Value → Bool) (reads : ReadsSlotPresence handles observe) :
    observe <$> RegistrationNativeRecordViewCrypto.real setup codec route work =
      (fun result => observe (slotTraceView result.1)) <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          ((slotTrace work).run (fun _ => none))).run PqxdhRecordLiftWorld.initial := by
  have canonical (view : RegistrationNativeRecordPackage.View n E Value) :
      observe view = observe (slotTraceView (view.result, view.slots)) :=
    reads _ _ rfl (fun _ _ _ _ => Iff.rfl)
  have original : observe <$> RegistrationNativeRecordViewCrypto.real setup codec route work =
      (fun result => observe (slotTraceView (result.1.1, handleSlot result.1.2))) <$>
        PqxdhRecordLiftProtocol.execute (PqxdhRecordLiftWorldCompiler.realPolicy setup codec) setup codec route
          (CborRecordWorldClient.client work) PqxdhRecordLiftProtocol.initialControl PqxdhRecordLiftProtocol.initialPrivate := by
    rw [RegistrationNativeRecordViewCrypto.real_source, PqxdhRecordLiftMixedWorld.policy_real,
      PqxdhRecordLiftProtocol.execute, PqxdhRecordLiftProtocol.schedule, erase_cursor_execution]
    simp only [Functor.map_map]
    congr 1
    funext result
    exact canonical (RegistrationNativeRecordPackage.nativeView (result.1.1.1, result.1.2) result.2.produced)
  rw [original]
  unfold PqxdhRecordLiftProtocol.execute PqxdhRecordLiftProtocol.schedule
  rw [slot_trace_observe_service _ codec.frameRead route (CborRecordWorldClient.client work)
    PqxdhRecordLiftProtocol.initialControl (fun _ => none)
    (by funext handle; cases handle <;> rfl) PqxdhRecordLiftProtocol.initialPrivate
    (fun outcome slots => observe (slotTraceView (outcome, slots)))]
  rw [slot_trace_client]
  have physical := congrArg (Functor.map (fun result => observe (slotTraceView result.1)))
    (PqxdhRecordLiftProtocol.initial_schedule_source setup codec route
      (CborRecordWorldClient.client ((slotTrace work).run (fun _ => none))))
  have filtered := CborRecordWorldSimulation.client_simulation setup codec route
    ((slotTrace work).run (fun _ => none)) PqxdhRecordLiftWorld.initial
  rw [CborRecordWorldCursor.initial_shell.1] at filtered
  rw [filtered] at physical
  simpa only [PqxdhRecordLiftProtocol.execute, PqxdhRecordLiftProtocol.schedule, Functor.map_map,
    Function.comp_def, Prod.map_def, id_eq, PqxdhRecordLiftProtocol.rejoin] using physical

/-- The actual slot-reading observer also has the law of a complete private seed table sampled before the same guarded World run. Existing cached cells are overlaid exactly; the entire traced client result is retained. -/
theorem real_slot_trace_eager {ι KemSK Reader Response E Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome E Value))
    (handles : Value × RegistrationNativeLedger.State → PqxdhDeploymentInterface.Handle → Prop)
    (observe : RegistrationNativeRecordPackage.View n E Value → Bool) (reads : ReadsSlotPresence handles observe) :
    LazyOracleDiscard.LawEq
      (observe <$> RegistrationNativeRecordViewCrypto.real setup codec route work)
      (do
        let seeds ← $ᵗ RegistrationNativeG3SeedTableCompletion.Table n
        (fun result => observe (slotTraceView result.1)) <$>
          (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
            ((slotTrace work).run (fun _ => none))).run
            (RegistrationNativeSeedDelayCore.lens.set PqxdhRecordLiftWorld.initial
              ⟨fun slot => some (OracleComp.completeTable
                (RegistrationNativeSeedDelayCore.lens.get PqxdhRecordLiftWorld.initial) seeds slot)⟩)) := by
  rw [real_slot_trace setup codec route work handles observe reads]
  have completed := (RegistrationNativeG3SeedTableCompletion.uniform_program setup codec route
    ((slotTrace work).run (fun _ => none)) PqxdhRecordLiftWorld.initial).map
    (fun result => observe (slotTraceView result.1))
  simpa only [map_bind, Functor.map_map, Prod.map_def, id_eq] using completed.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotUpdate

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotUpdate excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_slot_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_slot_update

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_slot_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_slots]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTrace

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTrace includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotUpdate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_erase

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_erase excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_agrees

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_agrees includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_slot_update]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_service_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_service_agrees

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_service_agrees includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_agrees]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_client includes [BeaconcryptCore.Computational.CborRecordWorldClient.refusal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_agrees]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe_service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe_service

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe_service includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTraceView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTraceView

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTraceView excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_observe_service,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.initial_schedule_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace_eager

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace_eager includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace,
  BeaconcryptCore.Computational.RegistrationNativeG3SeedTableCompletion.uniform_program]
