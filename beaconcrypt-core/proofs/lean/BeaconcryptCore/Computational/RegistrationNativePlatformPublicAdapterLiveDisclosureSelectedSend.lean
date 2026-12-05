-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate
/-! The full selected-material send driver uses the current stateful fallible writer beneath its original source admission, KDF response conversion and whole-kernel publication. A retained private response table is explicit comparison context. This module supplies the dynamic-writer compiler seam; actual high-run selected-table construction and primitive-switch losses are separate consuming obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open RawCtxSelectedMessageKey (Slot interpret)
open AdaptiveCtxDynamicKnownKeys
variable {P E : Type}
noncomputable local instance (prop : Prop) : Decidable prop := Classical.propDecidable prop
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Base (P : Type) := StateT P (OracleComp Spec)

noncomputable def native (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp)
  | .inl request => pure (RawCtxFunctionalFamily.execute prior request)
  | .inr pending => Option.map (RawCtxSourceSend.encrypted (RawCtxSourceSend.arguments pending)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve)
        (RawCtxSourceSeal.sealInput (RawCtxSourceSend.arguments pending))

noncomputable def original (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    QueryImpl (SendServices RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp)
  | .inl address => pure (prior address)
  | .inr pending => native crypto reserve (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next))
      (.inr (RawCtxInterpretedSend.nativeSeal (RawCtxInterpretedSend.mapSeal (interpret key) pending)))

/-- The same full retained KDF response is decoded before the current dynamic source seal. -/
theorem derive_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (request : SymmetricRatchetKdfRequest) :
    (fun value : RatchetChain × Slot => (value.1, interpret key value.2)) <$>
      ((original crypto reserve prior parent key target nonce next ∘ₛ sendCompiler parent target nonce next) (.inl request)) =
    pure (RawCtxInterpretedReceive.decodeResponse
      (RawCtxFunctionalFamily.execute (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) request)) := by
  simp only [QueryImpl.compose, sendCompiler, ← QueryImpl.simulateQ_compose]
  change (fun value : RatchetChain × Slot => (value.1, interpret key value.2)) <$>
    simulateQ (fun address => (pure (prior address) : StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp FullOutput))
      (derive parent target nonce next request) = _
  rw [derive_evaluated, map_pure]
  cases parent <;> simp only [privateTable, RawCtxSelectedMessageKdf.step_exact, RawCtxSelectedMessageKdf.later_exact]

/-- The whole native source send is the same opaque driver with its exact current source seal and stateful writer, including exhaustion and optional writer failure. -/
theorem native_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (native crypto reserve (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
      (RawCtxSourceSend.send (RawCtxSelectedMessageReveals.nativeKernel key kernel) context) =
    (fun result => (RawCtxSelectedMessageReveals.nativeKernel key result.1, result.2)) <$>
      simulateQ (original crypto reserve prior parent key target nonce next)
        (RawCtxSelectedMessageDriver.send parent target nonce next kernel context) := by
  rw [RawCtxSelectedMessageDriver.send, ← QueryImpl.simulateQ_compose]
  apply RawCtxInterpretedSend.send_interpreted (interpret key)
  · intro request
    exact (derive_source crypto reserve prior parent key target nonce next request).symm
  · intro pending
    exact (simulateQ_spec_query (original crypto reserve prior parent key target nonce next) (.inr pending)).symm

noncomputable def service (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl (SendServices RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) (OptionT (Base P))
  | .inl address => pure (prior address)
  | .inr pending => OptionT.mk (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing crypto reserve pending)

noncomputable def send (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    Base P (Option (Kernel × Option RawCtxSourceSend.Encrypted)) :=
  (simulateQ (service crypto reserve prior) (RawCtxSelectedMessageDriver.send parent target nonce next kernel context)).run

/-- The executable full send derives locally before its single selected/known source seal and genuine allocator continuation. -/
theorem send_cases (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    send crypto reserve prior parent target nonce next kernel context =
      match RawCtxInterpretedSend.normalBegin kernel context with
      | .exhausted entry _ => pure (some (entry, none))
      | .requested pending =>
        let ready := RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
        Option.map (fun output => (ready.advanced, output)) <$>
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing crypto reserve ready := by
  simp only [send, RawCtxSelectedMessageDriver.send, ← QueryImpl.simulateQ_compose, RawCtxInterpretedSend.send]
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => rfl
  | requested pending =>
    simp only [RawCtxInterpretedSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      QueryImpl.compose, sendCompiler, ← QueryImpl.simulateQ_compose]
    change ((do
      let reply ← simulateQ (fun address => (pure (prior address) : OptionT (Base P) FullOutput))
        (derive parent target nonce next pending.request)
      let sealed ← OptionT.mk (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing crypto reserve
        (RawCtxInterpretedSend.ready pending reply))
      pure ((RawCtxInterpretedSend.ready pending reply).advanced, sealed)).run) = _
    rw [derive_evaluated]
    simp only [pure_bind, OptionT.run_bind, OptionT.run_mk, OptionT.run_pure, Option.elimM]
    cases parent <;> simp only [RawCtxSelectedSendCompiler.deriveValue]
    all_goals rw [map_eq_bind_pure_comp]
    all_goals apply bind_congr
    all_goals intro reply; cases reply <;> rfl


/-- The same native source admission and full retained response determine the exact dynamic source pending seal before its optional writer result. -/
theorem original_cases (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (original crypto reserve prior parent key target nonce next)
      (RawCtxSelectedMessageDriver.send parent target nonce next kernel context) =
      match RawCtxInterpretedSend.normalBegin kernel context with
      | .exhausted entry _ => pure (entry, none)
      | .requested pending =>
        let ready := RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
        (fun output => (ready.advanced, output)) <$> original crypto reserve prior parent key target nonce next (.inr ready) := by
  simp only [RawCtxSelectedMessageDriver.send, ← QueryImpl.simulateQ_compose, RawCtxInterpretedSend.send]
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => rfl
  | requested pending =>
    simp only [RawCtxInterpretedSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      QueryImpl.compose, sendCompiler, ← QueryImpl.simulateQ_compose]
    change (do
      let reply ← simulateQ (fun address => (pure (prior address) : StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp FullOutput))
        (derive parent target nonce next pending.request)
      let sealed ← original crypto reserve prior parent key target nonce next (.inr (RawCtxInterpretedSend.ready pending reply))
      pure ((RawCtxInterpretedSend.ready pending reply).advanced, sealed)) = _
    rw [derive_evaluated]
    simp only [pure_bind, bind_pure_comp]
    rfl

/-- Before the separately recorded selected nonce stop, the complete executable send preserves its same source pending seal, full kernel publication, actual writer refusal and P/cache effects. -/
theorem send_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (decode : AdaptiveCtxReceive.RawDecoder)
    (previous : P) (before : SourceState)
    (clear : ¬RawCtxSelectedSendCompiler.Stops prior parent target nonce next kernel context before) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((send crypto reserve prior parent target nonce next kernel context).run previous)).run before =
    (fun result => (some result.1, result.2)) <$>
      (simulateQ (original crypto reserve prior parent key target nonce next)
        (RawCtxSelectedMessageDriver.send parent target nonce next kernel context)).run (previous, before.cache) := by
  rw [send_cases, original_cases]
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual =>
    simp only [StateT.run_pure, simulateQ_pure, map_pure]
  | requested pending =>
    let ready := RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
    have fresh : ∀ value, ready.material = .hidden value → ready.context.associatedData.length = 151 →
        value ∉ before.selected.1.usedNonces := by
      intro value hidden width used
      apply clear
      simpa only [RawCtxSelectedSendCompiler.Stops, started] using
        (show RawCtxSelectedSendCompiler.Repeated ready before from ⟨value, hidden, width, used⟩)
    have source := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_source
      crypto key decode reserve ready previous before fresh
    have mapped := congrArg (fun work =>
      (fun result => (Option.map (fun output => (ready.advanced, output)) result.1, result.2)) <$> work) source
    simp only [StateT.run_map, simulateQ_map, Functor.map_map, Option.map_some, original, native] at mapped ⊢
    exact mapped


/-- All full-send branches are retained: the only added branch is the explicit selected nonce stop, independently of native writer refusal. -/
theorem send_source_cases (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (decode : AdaptiveCtxReceive.RawDecoder)
    (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((send crypto reserve prior parent target nonce next kernel context).run previous)).run before =
    if RawCtxSelectedSendCompiler.Stops prior parent target nonce next kernel context before then
      pure (none, previous, before.cache)
    else (fun result => (some result.1, result.2)) <$>
      (simulateQ (original crypto reserve prior parent key target nonce next)
        (RawCtxSelectedMessageDriver.send parent target nonce next kernel context)).run (previous, before.cache) := by
  classical
  by_cases stopped : RawCtxSelectedSendCompiler.Stops prior parent target nonce next kernel context before
  · rw [ite_eq_left stopped, send_cases]
    cases started : RawCtxInterpretedSend.normalBegin kernel context with
    | exhausted entry actual => simp only [RawCtxSelectedSendCompiler.Stops, started] at stopped
    | requested pending =>
      simp only [RawCtxSelectedSendCompiler.Stops, started] at stopped
      obtain ⟨value, hidden, width, used⟩ := stopped
      simp only [StateT.run_map, simulateQ_map, Functor.map_map]
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_repeat crypto key decode reserve
        (RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request))
        previous before value hidden width used, map_pure]
      rfl
  · rw [ite_eq_right stopped]
    exact send_source crypto reserve prior parent key target nonce next kernel context decode previous before stopped

/-- One entire attempted send pays its actual selected/known call and the original allocator's uniform allowance, including exhaustion and every refusal. -/
theorem send_queries (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (coins : Nat)
    (bounded : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound coins)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (previous : P) :
    ((send crypto reserve prior parent target nonce next kernel context).run previous).IsTotalQueryBound (1 + coins) := by
  rw [send_cases]
  cases RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => trivial
  | requested pending =>
    simpa only [StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_queries crypto reserve coins bounded
        (RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)) previous


/-- The production retained lookup is exactly the current dynamic native send backend on its real KDF, hash and writer leaves; no primitive/source-run equality is assumed. -/
theorem native_production (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    native source.crypto reserve (PqxdhJointKdf.productionStream source.crypto) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source source reserve ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ
        RawCtxSourceSend.adapter := by
  funext query
  cases query with
  | inl request =>
    simp only [native, QueryImpl.apply_compose, RawCtxSourceSend.adapter, RawCtxMixedOwner.sendAdapter,
      RawCtxSourceSeal.nativeAdapter, RawCtxMixedOwner.sendLift, simulateQ_spec_query]
    rfl
  | inr pending =>
    have inclusion : RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift =
        RegistrationNativePlatformOrdinaryWorldSeal.inject := by
      funext selected
      rcases selected with input | (bytes | frame)
      all_goals simp only [QueryImpl.apply_compose, RawCtxSourceSeal.sealLift, RawCtxMixedOwner.sendLift,
        RegistrationNativePlatformOrdinaryWorldSeal.inject, simulateQ_spec_query]
    simp only [native, QueryImpl.apply_compose, RawCtxSourceSend.adapter, bind_pure_comp,
      simulateQ_map, simulateQ_spec_query, RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter]
    rw [← QueryImpl.simulateQ_compose RawCtxMixedOwner.sendLift RawCtxSourceSeal.sealLift, inclusion,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_native]
    rw [QueryImpl.simulateQ_compose]


/-- Every complete current native send program, including its real KDF prefix and dynamic writer, projects to the production retained backend on the same P/cache. -/
theorem actual_source {I KemSK Reader Response A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) A)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (fun result => (result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RawCtxMixedOwner.sendAdapter (simulateQ RawCtxSourceSend.adapter work))).run (counts, cache)).run previous =
    (simulateQ (native setup.source.crypto reserve (PqxdhJointKdf.productionStream setup.source.crypto)) work).run (previous, cache) := by
  rw [native_production, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program setup codec reserve
    (simulateQ RawCtxMixedOwner.sendAdapter (simulateQ RawCtxSourceSend.adapter work)) (previous, (counts, cache))
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten] at actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinaryProject, Functor.map_map,
    Prod.map, id_eq] using actual

/-- Restoring the real complete response at an actual selected source address changes no prior private binding, including aliases. -/
theorem production_table (source : FixedHkdfSha512NoSaltSource) (target : RootOutput) :
    let prior := PqxdhJointKdf.productionStream source.crypto
    let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
    privateTable prior none target
      (RawCtxSelectedMessageKdf.response (PqxdhOrderedChainHybrids.material output).1
        (PqxdhOrderedChainHybrids.material output).2 (PqxdhOrderedChainHybrids.nextChain output)) = prior := by
  dsimp only
  have parts (output : FullOutput) : RawCtxSelectedMessageKdf.response (PqxdhOrderedChainHybrids.material output).1
      (PqxdhOrderedChainHybrids.material output).2 (PqxdhOrderedChainHybrids.nextChain output) = output :=
    PqxdhOrderedChainHybrids.materialChainEquiv.symm_apply_apply output
  rw [parts]
  funext address
  simp only [privateTable, RawCtxSelectedParentPrivatePatch.privatePatch]
  split
  · rename_i same
    rw [same]
  · rfl


/-- The complete current native send has the key-free executable compiler at its actual selected source output derived internally. Every writer/allocator failure is retained; the separately charged nonce stop remains explicit. -/
theorem actual_send {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RootOutput) (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (decode : AdaptiveCtxReceive.RawDecoder)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (before : SourceState) :
    let prior := PqxdhJointKdf.productionStream setup.source.crypto
    let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
    let key := (PqxdhOrderedChainHybrids.material output).1
    let nonce := (PqxdhOrderedChainHybrids.material output).2
    let next := PqxdhOrderedChainHybrids.nextChain output
    (fun result => (result.1.1.map (Prod.map (RawCtxSelectedMessageReveals.nativeKernel key) id), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        ((send setup.source.crypto reserve prior none target nonce next kernel context).run previous)).run before =
    if RawCtxSelectedSendCompiler.Stops prior none target nonce next kernel context before then
      pure (none, previous, before.cache)
    else (fun result => (some result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RawCtxMixedOwner.sendAdapter (simulateQ RawCtxSourceSend.adapter
          (RawCtxSourceSend.send (RawCtxSelectedMessageReveals.nativeKernel key kernel) context)))).run
            (counts, before.cache)).run previous := by
  dsimp only
  let prior := PqxdhJointKdf.productionStream setup.source.crypto
  let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
  let key := (PqxdhOrderedChainHybrids.material output).1
  let nonce := (PqxdhOrderedChainHybrids.material output).2
  let next := PqxdhOrderedChainHybrids.nextChain output
  let expose := fun result : Option (Kernel × Option RawCtxSourceSend.Encrypted) × (P × CtxRomAuth.CtxRO.QueryCache) =>
    (result.1.map (Prod.map (RawCtxSelectedMessageReveals.nativeKernel key) id), result.2)
  have compiled := congrArg (fun work => expose <$> work)
    (send_source_cases setup.source.crypto reserve prior none key target nonce next kernel context decode previous before)
  simp only [Functor.map_map, apply_ite, map_pure, expose, Option.map_none, Option.map_some, Prod.map, id_eq] at compiled
  have nativeRun := congrArg (fun work => work.run (previous, before.cache))
    (native_source setup.source.crypto reserve prior none key target nonce next kernel context)
  rw [production_table, StateT.run_map] at nativeRun
  have actual := (actual_source setup codec reserve
    (RawCtxSourceSend.send (RawCtxSelectedMessageReveals.nativeKernel key kernel) context) counts previous before.cache).trans nativeRun
  have mapped := congrArg (fun work => (fun result => (some result.1, result.2)) <$> work) actual
  simp only [Functor.map_map] at mapped
  rw [← mapped] at compiled
  change _ = (if RawCtxSelectedSendCompiler.Stops prior none target nonce next kernel context before then
    pure (none, previous, before.cache) else _)
  by_cases stopped : RawCtxSelectedSendCompiler.Stops prior none target nonce next kernel context before
  · simpa only [stopped, ite_true] using compiled
  · simpa only [stopped, ite_false] using compiled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.derive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_cases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.original_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.original_cases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_source_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_source_cases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.actual_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.production_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.production_table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.actual_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.actual_send
