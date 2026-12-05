-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction

/-! The concrete typed and raw low dispatchers preserve every old live root/kernel association. Their two actual root-table writes use the consumed Build token or the final Finish observation, and are joined to those same reached native kernels. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B : Type} {base : OracleSpec I}

private theorem lift_coherent (client : StateG CellService.Handle source KemSK) (work : ServiceM n source P KemSK A)
    (body : ∀ before, Coherent client before.1.1 → ∀ result ∈ support (work.run before), Coherent client result.2.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : Coherent client before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.liftObserved work).run before)) : Coherent client result.2.2.1.1 := by
  rw [Component.Commands.lift_observed_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 held actual called

private theorem mapped_lift_coherent (client : StateG CellService.Handle source KemSK)
    (change : A → B) (work : ServiceM n source P KemSK A)
    (body : ∀ before, Coherent client before.1.1 → ∀ result ∈ support (work.run before), Coherent client result.2.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : Coherent client before.2.1.1)
    (result : B × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.liftObserved (change <$> work)).run before)) : Coherent client result.2.2.1.1 := by
  apply lift_coherent client _ _ before held result reached
  intro current initial actual ran
  rw [StateT.run_map, support_map] at ran
  obtain ⟨middle, called, rfl⟩ := ran
  exact body current initial middle called

variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)

private theorem records_coherent (client : StateG CellService.Handle source KemSK)
    (query : RecordQuery) (before : State n source P KemSK)
    (held : Coherent client before.1.1)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query).run before)) : Coherent client result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_next client before.1.1 _ held
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.queries_next cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before result reached)

attribute [local irreducible] Component.ServerAccept.observed

/-- Every literal typed controller preserves all previous client root associations on its same reached native state. -/
theorem typed_old (client : StateG CellService.Handle source KemSK) (rootIndex : Nat) (exposed : Bool)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : Coherent client before.2.1.1)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    Coherent client result.2.2.1.1 := by
  cases query with
  | inl coin =>
      apply lift_coherent client _ _ before held result reached
      intro state initial actual ran
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
        client state.1.1 _ initial
        (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform coin state actual ran).2
  | inr command =>
      cases command with
      | create edPin mlPin keyId =>
          exact lift_coherent client _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_client
            cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge client
            edPin mlPin keyId) before held result reached
      | bundle owner =>
          exact mapped_lift_coherent client _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_client
            cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer
            client owner) before held result reached
      | accept packet =>
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client before.2.1.1 _ held
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_observed cfg.setup cfg.checks cfg.representation
              cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet
              before result reached).2
      | build handle application =>
          apply mapped_lift_coherent client _ _ ?_ before held result reached
          intro state initial actual ran
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client state.1.1 _ initial
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.build_fields cfg.setup.source
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
              cfg.helper cfg.writer handle application state actual ran).2
      | finish owner packet =>
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client before.2.1.1 _ held
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing cfg.setup cfg.selected cfg.pairs
              cfg.publicKey cfg.challenge exposed rootIndex owner packet before result reached)
      | hmac key message =>
          change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | hash bytes =>
          apply lift_coherent client _ _ before held result reached
          intro state initial actual ran
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client state.1.1 _ initial
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash bytes state actual ran).2
      | serverSend key plaintext =>
          exact lift_coherent client _ (records_coherent cfg client (.inl (.inl (plaintext, key)))) before held result reached
      | serverRaw raw =>
          exact lift_coherent client _ (records_coherent cfg client (.inl (.inr raw))) before held result reached
      | beaconSend owner plaintext =>
          exact lift_coherent client _ (records_coherent cfg client (.inr (owner, .inl plaintext))) before held result reached
      | beaconRaw owner raw =>
          exact lift_coherent client _ (records_coherent cfg client (.inr (owner, .inr raw))) before held result reached

/-- The actual typed program composes preservation along its own supported intermediate native states. -/
theorem typed_program (client : StateG CellService.Handle source KemSK) (rootIndex : Nat) (exposed : Bool)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : Coherent client before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    Coherent client result.2.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (typed_old cfg client rootIndex exposed query before held middle called) result continued

/-- The original raw low adapter retains every older live client root through its exact typed AST and observations. -/
theorem low_old (client : StateG CellService.Handle source KemSK) (rootIndex parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    Coherent client result.2.1.1 := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact typed_program cfg client rootIndex _ _ ([], before) held actual called

private def buildBytes (result : Option (RustM (Option (U64 × alloc.vec.Vec U8)))) :
    RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result.getD (.ok none)
  .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

/-- The actual Build low reply updates its new client root from the same pre-call consumed token. -/
theorem low_build (client : StateG CellService.Handle source KemSK) (rootIndex parsed handle : Nat)
    (payload : Option (Slice U8)) (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (Option PqxdhServerRegistrationPublication.Response × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed
      (.inl (.inr (.build handle payload)))).run before)) :
    Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build
      handle result.1.1 ((view before.1.1).tokens handle) client.roots)} result.2.1.1 := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.build handle payload)))) =
        RegistrationNativeRawAdapter.responseOption <$> (RegistrationNativeRawAdapter.TypedSpec.query
          (.inr (.build handle (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) :
          OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option (U64 × Pqxdh.Bytes)))) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.build handle (payload.map TranscriptAuthParts.absSlice)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Component.Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
      (.inl (.inl (parsed, .inl (.inr (.build handle payload)))))
  have fixed : result ∈ support
      ((fun actual : Option PqxdhServerRegistrationPublication.Response ×
          (List (Option CellService.Handle) × State n source P KemSK) =>
        ((actual.1, actual.2.1), actual.2.2)) <$>
        ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.responseOption <$> (RegistrationNativeRawAdapter.TypedSpec.query
            (.inr (.build handle (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) :
              OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option (U64 × Pqxdh.Bytes)))))).run ([], before))) := reached
  clear reached
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map,
    Component.Commands.typedQueries, Component.Commands.lift_observed_run,
    Functor.map_map, support_map] at fixed
  obtain ⟨actual, called, rfl⟩ := fixed
  have aligned := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_client cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
    cfg.helper cfg.writer handle _ client before held actual called
  change Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build
    handle (RegistrationNativeRawAdapter.responseOption (buildBytes actual.1)) ((view before.1.1).tokens handle) client.roots)} actual.2.1.1
  cases reply : actual.1 with
  | none => simpa [reply, buildBytes, RegistrationNativeRawAdapter.responseOption,
        RegistrationNativeRawAdapter.resultOption, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build] using aligned
  | some value =>
      cases value with
      | fail error => simpa [reply, buildBytes, RegistrationNativeRawAdapter.responseOption,
        RegistrationNativeRawAdapter.resultOption, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build] using aligned
      | div => simpa [reply, buildBytes, RegistrationNativeRawAdapter.responseOption,
        RegistrationNativeRawAdapter.resultOption, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build] using aligned
      | ok optional => cases optional with
        | none => simpa [reply, buildBytes, RegistrationNativeRawAdapter.responseOption,
        RegistrationNativeRawAdapter.resultOption, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build] using aligned
        | some published => simpa [reply, buildBytes, RegistrationNativeRawAdapter.responseOption,
        RegistrationNativeRawAdapter.resultOption, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build] using aligned

/-- The actual Finish low reply updates its new client root from that same reached observation list. -/
theorem low_finish (client : StateG CellService.Handle source KemSK) (rootIndex parsed index : Nat)
    (raw : Slice U8) (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (Option Pqxdh.Bytes × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed
      (.inl (.inr (.finish index raw)))).run before)) :
    Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.finishG index
      result.1.1 (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.1.2) client.roots)} result.2.1.1 := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.finish index raw)))) =
        RegistrationNativeRawAdapter.resultOption <$> (RegistrationNativeRawAdapter.TypedSpec.query
          (.inr (.finish index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
            (TranscriptAuthParts.absSlice raw)))) : OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option Pqxdh.Bytes))) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.finish index (TranscriptAuthParts.absSlice raw)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Component.Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
      (.inl (.inl (parsed, .inl (.inr (.finish index raw)))))
  have fixed : result ∈ support
      ((fun actual : Option Pqxdh.Bytes × (List (Option CellService.Handle) × State n source P KemSK) =>
        ((actual.1, actual.2.1), actual.2.2)) <$>
        ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.resultOption <$> (RegistrationNativeRawAdapter.TypedSpec.query
            (.inr (.finish index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
              (TranscriptAuthParts.absSlice raw)))) :
              OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option Pqxdh.Bytes))))).run ([], before))) := reached
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Component.Commands.typedQueries,
    Functor.map_map, support_map] at fixed
  obtain ⟨actual, called, rfl⟩ := fixed
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client cfg.setup cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed rootIndex index _ client ([], before) held actual called

/-- Every actual low callback preserves coherence after its original generic client root updater, including all refused send constructors. -/
theorem low_client (client : StateG CellService.Handle source KemSK) (rootIndex parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG query result.1.1
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.1.2) (view before.1.1).tokens client.roots)} result.2.1.1 := by
  cases query with
  | inl query =>
      cases query with
      | inl coin => exact low_old cfg client rootIndex parsed _ before held result reached
      | inr command =>
          cases command with
          | build handle payload => exact low_build cfg client rootIndex parsed handle payload before held result reached
          | finish index raw => exact low_finish cfg client rootIndex parsed index raw before held result reached
          | _ => exact low_old cfg client rootIndex parsed _ before held result reached
  | inr refused => cases refused <;> exact low_old cfg client rootIndex parsed _ before held result reached

/-- The complete original private low update, including its scope and snapshot fields, preserves the root/kernel invariant. -/
theorem after_low (client : StateG CellService.Handle source KemSK) (rootIndex parsed : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    Coherent (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query result.1.1 result.1.2
      (view before.1.1) client) result.2.1.1 :=
  low_client cfg client rootIndex parsed query before held result reached

omit primitive in
/-- The actual public view supplies its exact pre-call view and preserves the same live root association. -/
theorem view_fields (client : StateG CellService.Handle source KemSK)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK)
    (reached : result ∈ support (Component.viewWord.run before)) :
    result.1 = view before.1.1 ∧ Coherent client result.2.1.1 := by
  simp only [Component.viewWord, Component.cellWork, viewQuery, StateT.run, simulateQ_pure,
    support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨rfl, held⟩

variable {budget : PqxdhDeploymentInterface.Budget}

omit primitive in
/-- Actual disclosure retains the same live kernels and every original policy and cell-stop outcome. -/
theorem read_old (client : StateG CellService.Handle source KemSK)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK)
    (reached : result ∈ support ((Component.readWord created credential target transcript request).run before)) :
    Coherent client result.2.1.1 := by
  simp only [Component.readWord, Component.cellWork, readQuery, StateT.run, simulateQ_bind,
    simulateQ_pure, mem_support_bind_iff] at reached
  obtain ⟨reply, _, reached⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

/-- Every actual public Word query preserves old root associations; the low callback separately supplies its exact new-entry update. -/
theorem word_old (client : StateG CellService.Handle source KemSK) (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    Coherent client result.2.1.1 := by
  cases query with
  | view => exact (view_fields client before held result reached).2
  | low parsed query => exact low_old cfg client rootIndex parsed query before held result reached
  | read transcript request => exact read_old client cfg.created cfg.credential target transcript request before held result reached
  | kem handle =>
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
        client before.1.1 _ held (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.read_kem cfg.setup cfg.selected
          cfg.pairs cfg.publicKey cfg.challenge handle before result reached).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_old

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_old includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_old]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_old

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_old includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.typed_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_build

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_build includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_finish

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_finish includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_build]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.after_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.after_low

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.after_low includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.view_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.view_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.read_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.read_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.word_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.word_old

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.word_old includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.low_old]
