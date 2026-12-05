-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw
import VCVio.OracleComp.EvalDist.Sum
/-! Slot partition of the initial-payload left-or-right bound.

The skeleton `InitialPayloadLorSkeleton.lor_of_hops` splits the opaque hidden material game at target `t` by the value `o : Option Slot` of the private slot tracker, the initial-key slot that the challenge Build actually demanded (`none` when there was no selected demand or the startup failed). This module instantiates the skeleton's `component` games and discharges its two hypotheses `partition` and `slotSource`.

`run` is the joint law of public result and tracker over the hidden game's draws: the challenger prefix `LorHiddenForm.draw`, one uniform initial-material table and the reference tracked warm run `LorSlotLaw.reference`, in which no slot is selected and every slot is read from the table as a known key. `component event o` is the probability that `event` holds and the tracker equals `o` in `run`.

- `after_reference`: the hidden game after its draws (`LorHiddenForm.after`) is the public event of the reference run, for every prefix and material table (the hidden game's startup is replaced by the tracked startup as in `LorSlotClient`, and the stage is joined with the CTX client at the out-of-range selected index through `LorJoin.stage_ctx`). `hidden_reference` lifts this through `LorHiddenForm.hidden_form`.
- `partition`: the hidden game's success mass is the sum of the component masses over all `o : Option Slot` (an exact finite partition by the tracker value; failed startups and runs without a selected demand stay in the `none` component).
- `slot_source`: the component for `some s` has the success mass of the per-slot unfiltered-nonce CTX game `LorSlotClient.unfiltered` at slot `s`, by `LorSlotClient.slot_uniform` and the joint selected-slot law `LorSlotLaw.warm_reference`.
- `partition_hop` and `slot_source_hop` restate the two results in the exact shape of the skeleton hypotheses (all bits, targets and event sides of `InitialPayloadLorPick.targetEvent`).

The only premises are the configuration resources `Conversion view` and `AeadLength` that `LorSlotClient.warm_stage`, `LorJoin.stage_ctx` and `LorSlotLaw.warm_reference` already take. There is no loss term, no cryptographic premise and no caller-supplied execution, event or secrecy equality. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (Outcome knownOf)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw (reference)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)

/-- A total finite picker partitions an event mass (generic probability arithmetic, as `InitialPayloadPartition.mass`). -/
private theorem mass {Index Result : Type} [Fintype Index] (work : ProbComp Result) (event : Result → Prop)
    (pick : Result → Index) :
    Pr{let result ← work}[event result] =
      ∑ index, Pr{let result ← work}[event result ∧ pick result = index] := by
  classical
  rw [prEvent_eq_tsum_ite]
  have exchange : (∑ index, Pr{let result ← work}[event result ∧ pick result = index]) =
      ∑' result, ∑ index, if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0 := by
    calc
      _ = ∑ index, ∑' result, if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0 :=
        Finset.sum_congr rfl (fun index _ => prEvent_eq_tsum_ite work (fun result => event result ∧ pick result = index))
      _ = _ := by
        simpa only [tsum_fintype] using
          (ENNReal.tsum_comm (f := fun (index : Index) (result : Result) =>
            if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0))
  rw [exchange]
  apply tsum_congr
  intro result
  by_cases actual : event result <;> simp [actual]

/-- The public event of an optional tracked outcome splits exactly over the tracker value (generic, no source term). -/
private theorem outcome_split {A : Type} {budget : Budget} (work : ProbComp (Outcome A budget)) (event : PublicResult A → Bool) :
    𝒟[(fun outcome => outcome.any fun value => event value.1) <$> work] {true} =
      ∑ o : Option (Slot budget),
        𝒟[(fun outcome => outcome.any fun value => event value.1 && decide (value.2.selected = o)) <$> work] {true} := by
  simp only [← prEvent_eq_evalDist_singleton, prEvent_map]
  rw [mass work _ (fun outcome => outcome.bind fun value => value.2.selected)]
  refine Finset.sum_congr rfl fun o _ => prEvent_congr _ _ _ ?_
  intro outcome
  cases outcome <;> simp

/-- At the out-of-range selected index `n`, the warm material journal table of a material table's own known keys and nonces is that material table. -/
private theorem table_cap {n : Nat} (materials : RegistrationNativeG3Tables.MaterialTable n) (key : CtxRomAuth.CtxKey) :
    materials = table n key (knownOf fun slot => (materials slot).1) (fun slot => (materials slot).2) := by
  funext slot
  have outside : slot.val ≠ n := Nat.ne_of_lt slot.isLt
  simp only [table, outside, ite_false, knownOf, slot.isLt, _root_.dite_true]

section Client
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget)

/-- The joint law of public result and slot tracker over the hidden game's draws: the challenger prefix, one uniform initial-material table and the reference tracked warm run without a selected slot. -/
noncomputable def run : ProbComp (Outcome A budget) := do
  let p ← draw setup budget t
  let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
  reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t p materials

/-- The skeleton component at tracker value `o`: the public event `event` holds and the slot tracker equals `o`, in the reference tracked warm run over the hidden game's draws. -/
noncomputable def component (event : PublicResult A → Bool) (o : Option (Slot budget)) : ProbComp Bool := do
  let p ← draw setup budget t
  let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
  (fun outcome => outcome.any fun value => event value.1 && decide (value.2.selected = o)) <$>
    reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t p materials

/-- The hidden-form stage after the hidden game's public startup equals the same stage after the tracked startup of the per-slot client (as the private `LorSlotClient` lemma of the same name). -/
private theorem after_tracked (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary
        event budget t p materials previous =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
          setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed) >>= fun initialized =>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
          materials previous (initialized.1.map RegistrationNativeHiddenStartup.Started.native, initialized.2) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_native]
  unfold RegistrationNativePlatformG3UniformOpaqueNative.actual RegistrationNativePlatformG3UniformOpaqueNative.publicProgram
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.hidden_split, map_bind, map_bind]
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · simp [RegistrationNativePlatformG3UniformOpaqueNative.body, RegistrationNativePlatformG3RecordCoupling.hidden,
      RegistrationNativePlatformG3UniformOpaqueNative.observation,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage]
  · rw [Option.map_some, ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage_opaque,
      RegistrationNativePlatformG3UniformOpaqueNative.hidden_source]
    simp only [RegistrationNativePlatformG3RecordCoupling.hidden, RegistrationNativePlatformG3UniformOpaqueNative.body,
      simulateQ_map, StateT.run_map, Functor.map_map, RegistrationNativePlatformG3UniformOpaqueNative.observation]

/-- The public event of the reference run is the tracked startup followed by the hidden-form stage over the same table (the analogue of `LorSlotClient.warm_stage` at the out-of-range selected index). -/
private theorem reference_stage (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    (fun outcome => outcome.any fun value => event value.1) <$> reference setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit
        adversary previous budget t p materials =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
          setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed) >>= fun initialized =>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
          materials previous (initialized.1.map RegistrationNativeHiddenStartup.Started.native, initialized.2) := by
  unfold reference
  rw [map_bind]
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage]
  · have joined := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_ctx (setup := setup) (checks := checks)
      (wire := wire) (route := route) (source := source) (serverKeyId := serverKeyId) (view := view) (failure := failure)
      (allocation := allocation) (reserveRegistration := reserveRegistration) (reservePeer := reservePeer)
      (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer) (bounds := bounds) (bit := bit)
      (adversary := adversary) (event := event) (key := default) budget t p (budget.cap 4 + budget.cap 5)
      (knownOf fun slot => (materials slot).1) (fun slot => (materials slot).2) previous started.native reached converted length
      placeholder {}
    rw [← table_cap materials default] at joined
    simp only [Option.map_some]
    rw [joined]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, Option.any_some]
    rfl

/-- The hidden game after its draws, `LorHiddenForm.after` over any prefix and material table, is the public event of the reference tracked warm run over the same prefix and table. -/
theorem after_reference (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary
        event budget t p materials previous =
      (fun outcome => outcome.any fun value => event value.1) <$> reference setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit
        adversary previous budget t p materials := by
  rw [after_tracked, reference_stage setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted length]

/-- The opaque hidden material game at target `t` is equal in distribution to the public event of the joint run `run`. -/
theorem hidden_reference (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.hidden setup checks wire route source ensureInit
        identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        bounds bit adversary event budget t.2 previous =ᵈ
      (fun outcome => outcome.any fun value => event value.1) <$> run setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit
        adversary previous budget t := by
  refine (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.hidden_form setup checks wire route source ensureInit
    identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit
    adversary event budget t previous).trans ?_
  have same : (do
      let p ← draw setup budget t
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary
        event budget t p materials previous) =
      (fun outcome => outcome.any fun value => event value.1) <$> run setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit
        adversary previous budget t := by
    unfold run
    simp only [map_bind]
    apply bind_congr
    intro p
    apply bind_congr
    intro materials
    exact after_reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted
      length event p materials
  rw [same]

/-- Each component is the tracker-restricted public event of the joint run `run`. -/
private theorem component_run (event : PublicResult A → Bool) (o : Option (Slot budget)) :
    component setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t event o =
      (fun outcome => outcome.any fun value => event value.1 && decide (value.2.selected = o)) <$> run setup checks wire route
        source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t := by
  unfold component run
  simp only [map_bind]

/-- Slot partition: the success mass of the opaque hidden material game at target `t` is the sum, over all tracker values `o : Option Slot`, of the component masses. -/
theorem partition (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.hidden setup checks wire route source ensureInit
        identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        bounds bit adversary event budget t.2 previous] {true} =
      ∑ o, 𝒟[component setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t event o]
        {true} := by
  rw [← prEvent_eq_evalDist_singleton,
    (hidden_reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted
      length event).prEvent_eq (fun result => result = true),
    prEvent_eq_evalDist_singleton, outcome_split]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [component_run]

/-- Per-slot source law: the component at tracker value `some s` has the success mass of the per-slot unfiltered-nonce CTX game at slot `s`. -/
theorem slot_source (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (s : Slot budget) :
    𝒟[component setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t event (some s)] {true} =
      𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source ensureInit
        identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        placeholder bounds bit adversary previous budget t s event] {true} := by
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton,
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slot_uniform setup checks wire route source ensureInit
      identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds bit adversary previous budget t s event).prEvent_eq (fun result => result = true)]
  unfold component
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.warm_reference setup checks wire route source
    ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    placeholder bounds bit adversary previous budget t converted length s]
  rfl

end Client

section Hops
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (previous : Platform) (budget : Budget)

/-- The skeleton's `partition` hypothesis for the target events of `InitialPayloadLorPick`, at every experiment bit, target and event side. -/
theorem partition_hop (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    ∀ (bit : Bool) (t : Target budget) (w : Bool),
      𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.hidden setup checks wire route source ensureInit
          identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          bounds bit adversary (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) budget t.2 previous] {true} =
        ∑ o, 𝒟[component setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) o] {true} :=
  fun bit t _ => partition setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted
    length _

/-- The skeleton's `slotSource` hypothesis for the target events of `InitialPayloadLorPick`, with the per-slot unfiltered-nonce games of `LorSlotClient`. -/
theorem slot_source_hop (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    ∀ (bit : Bool) (t : Target budget) (w : Bool) (s : Slot budget),
      𝒟[component setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) (some s)] {true} =
        𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source ensureInit
          identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          placeholder bounds bit adversary previous budget t s
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true} :=
  fun bit t _ s => slot_source setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted
    length _ s

end Hops

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.after_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.after_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.hidden_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.hidden_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source_hop
