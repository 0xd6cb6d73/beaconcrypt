-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal
import BeaconcryptCore.Computational.RawCtxSelectedSealConsumer
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinarySealGate
/-! A selected/known opaque-material callback retains the actual probabilistic length-only writer gate after the private canonical serialization. The executable never receives the selected key. Its outer option is the selected nonce stop; its inner option is the genuine current source writer result. Source equations retain the whole mutable allocator P and shared hash cache. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RawCtxSelectedMessageKey (Slot interpret)
open RegistrationNativePlatformOrdinaryGate (gate)
variable {P E : Type}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

/-- The fallible source writer is the proved terminal capacity effect of the same private canonical seal, with no equation supplied by the caller. -/
theorem source_terminal (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSend.SealInput)
    (previous : P) (cache : CtxRO.QueryCache) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve)
      (RawCtxSourceSeal.sealInput input)).run (previous, cache) = (do
      let result ← (simulateQ ctxRandomOracle
        (simulateQ (RawCtxCanonicalSeal.romAdapter crypto CborRawCanonicalBuild.canonicalWriter)
          (RawCtxSourceSeal.sealInput input))).run cache
      let written ← (gate reserve List.length result.1).run previous
      pure (written.1, written.2, result.2)) := by
  simp only [RawCtxSourceSeal.sealInput, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source,
    RawCtxCanonicalSeal.romAdapter, StateT.run, bind_apply,
    pure_bind, crypto.aeadSeal_tag_length, ite_true]
  by_cases width : input.context.associatedData.length = 151
  all_goals simp only [width, ite_true, ite_false, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source, RawCtxCanonicalSeal.romAdapter,
    simulateQ_pure, bind_apply, pure_apply, pure_bind, bind_map_left]
  · simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro hashed
    simp only [simulateQ_spec_query, RawCtxCanonicalSeal.romAdapter, simulateQ_pure,
      pure_apply, pure_bind]
    rw [RegistrationNativePlatformOrdinaryGate.writer_late]
    simp only [bind_pure_comp]
    rfl
  · simp only [gate, pure_apply, pure_bind]


noncomputable def after (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reply : Option (Option RawCtxSourceSend.Encrypted)) : StateT P ProbComp (Option (Option RawCtxSourceSend.Encrypted)) :=
  match reply with
  | none => pure none
  | some value => some <$> gate reserve (fun value => value.ciphertext.length) value

/-- The actual private canonical serialization precedes the same allocator; only a selected nonce stop bypasses publication without a source reply. -/
noncomputable def sealing (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) :
    StateT P (OracleComp Spec) (Option (Option RawCtxSourceSend.Encrypted)) := fun previous => do
  let reply ← RawCtxSelectedSealConsumer.sealing crypto CborRawCanonicalBuild.canonicalWriter pending
  simulateQ PqxdhServerAuthCtxAmbient.coin ((after reserve reply).run previous)


/-- The entire real allocator continuation consumes only the original optional ciphertext and its own P; selected/known histories and the same source cache survive. -/
theorem sealing_run (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) ((sealing crypto reserve pending).run previous)).run before = (do
      let result ← (fun result => (result.1, result.2.cache)) <$>
        (simulateQ (sourceImpl true decode crypto key)
          (RawCtxSelectedSealConsumer.sealing crypto CborRawCanonicalBuild.canonicalWriter pending)).run before
      let allocated ← (after reserve result.1).run previous
      pure (allocated.1, allocated.2, result.2)) := by
  simp only [sealing, StateT.run, simulateQ_bind, bind_apply, map_bind, bind_map_left]
  apply bind_congr
  intro result
  have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
    ((after reserve result.1).run previous) result.2
  dsimp only [StateT.run] at coins
  rw [coins]
  simp only [Functor.map_map, bind_pure_comp]


def input (key : PqxdhSecretInputKdf.RootOutput)
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) : RawCtxSourceSend.SealInput :=
  RawCtxSourceSend.arguments (RawCtxInterpretedSend.nativeSeal (RawCtxInterpretedSend.mapSeal (interpret key) pending))

/-- Before the explicit selected nonce stop, the entire opaque selected/known callback implements the literal current dynamic source seal, with actual optional writer refusal and all P/cache effects. -/
theorem sealing_source (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) (previous : P) (before : SourceState)
    (fresh : ∀ nonce, pending.material = .hidden nonce → pending.context.associatedData.length = 151 →
      nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) ((sealing crypto reserve pending).run previous)).run before =
    (fun result => (some (result.1.map (RawCtxSourceSend.encrypted (input key pending))), result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve)
        (RawCtxSourceSeal.sealInput (input key pending))).run (previous, before.cache) := by
  rw [sealing_run, RawCtxSelectedSealConsumer.sealing_source decode crypto key
    CborRawCanonicalBuild.canonicalWriter pending before fresh,
    source_terminal crypto reserve (input key pending) previous before.cache]
  simp only [map_bind, bind_map_left]
  apply bind_congr
  intro result
  simp only [after, StateT.run_map, map_pure]
  rw [RegistrationNativePlatformOrdinaryGate.gate_map]
  simp only [StateT.run_map, bind_map_left]
  rfl


/-- The all-input selected/known executable callback consumes the literal current native source sealer and actual writer. Only native counter bookkeeping is projected; no pure-writer/source-run premise is needed. -/
theorem actual_client {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (before : SourceState)
    (fresh : ∀ nonce, pending.material = .hidden nonce → pending.context.associatedData.length = 151 →
      nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        ((sealing setup.source.crypto reserve pending).run previous)).run before =
    (fun result => (some (result.1.1.map (RawCtxSourceSend.encrypted (input key pending))), result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RegistrationNativePlatformOrdinaryWorldSeal.inject
          (RawCtxSourceSeal.sealInput (input key pending)))).run (counts, before.cache)).run previous := by
  have actual := congrArg (fun computation =>
    (fun result => (some (result.1.map (RawCtxSourceSend.encrypted (input key pending))), result.2)) <$> computation)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.actual_source setup codec reserve
        (input key pending) counts previous before.cache)
  simp only [Functor.map_map] at actual
  exact (sealing_source setup.source.crypto key decode reserve pending previous before fresh).trans actual.symm


private theorem after_bound (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (coins : Nat)
    (bounded : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound coins)
    (reply : Option (Option RawCtxSourceSend.Encrypted)) (previous : P) :
    ((after reserve reply).run previous).IsTotalQueryBound coins := by
  cases reply with
  | none => trivial
  | some reply =>
    cases reply with
    | none => trivial
    | some value =>
      simp only [after, gate, StateT.run_map, StateT.run_bind]
      have tail : ∀ result : core.result.Result Unit E × P,
          ((match result.1 with
            | .Err _ => pure none
            | .Ok _ => pure (some value) : StateT P ProbComp (Option RawCtxSourceSend.Encrypted)).run result.2).IsTotalQueryBound 0 := by
        rintro ⟨result, state⟩
        cases result <;> trivial
      have total := OracleComp.isTotalQueryBound_bind (bounded value.ciphertext.length previous) tail
      simp only [IsTotalQueryBound, isQueryBound_map_iff]
      simp only [Nat.add_zero] at total
      convert total using 1
      rfl

/-- The exact executable callback costs at most one selected/known component request plus the genuine bounded public allocator's own uniform requests. No callback work is declared free. -/
theorem sealing_queries (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (coins : Nat)
    (bounded : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound coins)
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) (previous : P) :
    ((sealing crypto reserve pending).run previous).IsTotalQueryBound (1 + coins) := by
  unfold sealing
  apply OracleComp.isTotalQueryBound_bind
    (RawCtxSelectedSendCompiler.sealing_queries crypto CborRawCanonicalBuild.canonicalWriter pending)
  intro reply
  apply IsTotalQueryBound.simulateQ_of_step (after_bound reserve coins bounded reply previous)
  intro amount
  simp [PqxdhServerAuthCtxAmbient.coin, IsTotalQueryBound]


/-- The exact selected nonce stop bypasses every actual writer/allocator and retains the original component and P; it cannot be mistaken for native optional writer refusal. -/
theorem sealing_repeat (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) (previous : P) (before : SourceState)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (hidden : pending.material = .hidden nonce)
    (width : pending.context.associatedData.length = 151) (used : nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key) ((sealing crypto reserve pending).run previous)).run before =
      pure ((none, previous), before) := by
  simp only [sealing, StateT.run, simulateQ_bind, bind_apply]
  have repeated := RawCtxSelectedSealConsumer.sealing_repeat decode crypto key
    CborRawCanonicalBuild.canonicalWriter pending nonce hidden width before used
  dsimp only [StateT.run] at repeated
  rw [repeated]
  simp only [pure_bind, after, simulateQ_pure, pure_apply]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.source_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.source_terminal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.actual_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.actual_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing_repeat
