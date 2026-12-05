-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Ideal guarded common law of the initial-payload left-or-right proof.

`ideal_common` states that, for every accept-ordinal/Beacon-owner target `t`, every initial-key slot `s` and every challenge bit, the slot view `LorIdealRun.guardSome s` of the random run `LorIdealRun.R` of the per-slot key-free CTX client `LorSlotClient.slotCore` has the same distribution as for challenge bit `false`. `LorIdealRun.R` answers the selected-key queries of the client by the random-replay CTX interpreter (fresh random ciphertext of the right length for every selected seal, the stored plaintext for an opening of an issued ciphertext), so this is the statement that, in the ideal world and on the runs in which the challenge used initial-key slot `s`, the public view does not depend on which of the two equal-length challenge messages was sealed.

The proof runs on the literal per-slot client. Its prefix (the forwarded draws of the challenger prefix, of the client's own key table and of its nonce table) and its key-free startup client are the same programs for both bits: the bit occurs only in the attacker phase `LorSlotClient.attack`, so the comparison is made separately for every prefix value, every startup result and every reached reduction and receive state (`bind_common`). The attacker phase is `InitialPayloadCtxClient.compile`; simulated by the known-key reduction over the random-replay interpreter it is exactly the flattened ideal handler family `LorIdealStepFrame.family` run from the attacker-phase start state (`LorIdealStepFrame.family_run`), the empty monitor and the default tracker, which satisfies the challenge invariant. `slot_factor` shows that the slot view of the outcome is a fixed function `slotView` of the masked projected outcome of that family run (the tracker and the public monitor fields are kept by the projection, and a bad outcome never recorded slot `s`), and `LorIdealCommonFamily.family_common` shows that the masked projected outcome has the same law under both bits. Every statement is an exact equality or an equality in distribution on the actual source execution; there is no cryptographic assumption, loss term or caller-supplied execution premise. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack (stack stack_run)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame (View project bad)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun (R guardSome)

/-- The slot view read off a masked projected outcome of the ideal family: the public result when the tracker recorded slot `s`, and `none` otherwise or after masking. -/
def slotView {A : Type} {n : Nat} {KemSK ProviderState : Type} {source : RegistrationNativeMldsa.Source} {P : Type}
    (s : PqxdhRecordLiftInterface.Slot n) (publication : RegistrationNativeExperiment.Public)
    (observed : Option (A × View n KemSK ProviderState source P)) : Option (PublicResult A) :=
  observed.bind fun value =>
    if value.2.2.2.2.1.2.selected = some s then
      some (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult (publication, (value.1, value.2.1)))
    else none

/-- The slot view of an attacker-phase outcome is the slot view of its masked projected outcome. -/
theorem slot_factor {A : Type} {n : Nat} {KemSK ProviderState : Type} {source : RegistrationNativeMldsa.Source} {P : Type}
    (s : PqxdhRecordLiftInterface.Slot n) (publication : RegistrationNativeExperiment.Public) (answer : A) (monitor : Monitor)
    (ledgerState : RegistrationNativeLedger.State) (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (close : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    guardSome s (some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication
        ((answer, monitor), ledgerState), tracker)) =
      slotView s publication (maskOut (bad s) (answer, project (monitor, (ledgerState, (front, ((close, tracker), (known, history))))))) := by
  by_cases ended : bad s (project (monitor, (ledgerState, (front, ((close, tracker), (known, history))))))
  · have missed : tracker.selected ≠ some s := ended.2.2
    simp only [maskOut, ended, ite_true, slotView, Option.bind_none, guardSome, Option.bind_some, missed, ite_false]
  · simp only [maskOut, ended, ite_false, slotView, guardSome, Option.bind_some]
    rfl

/-- A bind whose continuations have the same observed law from every intermediate value and state has the same observed law. -/
private theorem bind_common {I Y X W σ : Type} {spec : OracleSpec.{0,0} I} (impl : QueryImpl spec (StateT σ ProbComp))
    (observe : X × σ → W) (first : OracleComp spec Y) (next next' : Y → OracleComp spec X) (state : σ)
    (rest : ∀ value state, observe <$> (simulateQ impl (next value)).run state =ᵈ observe <$> (simulateQ impl (next' value)).run state) :
    observe <$> (simulateQ impl (first >>= next)).run state =ᵈ observe <$> (simulateQ impl (first >>= next')).run state := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  exact EvalDistEq.bind_right _ fun result => rest result.1 result.2

/-- The random run is the run of the flattened known-key reduction over the random-replay interpreter from the initial states. -/
theorem R_reduction {ι KemSK : Type} {base : OracleSpec ι} (setup : Setup base KemSK) (decode : RawDecoder) {X : Type}
    (core : OracleComp AdaptiveCtxDynamicKnownKeys.Spec X) :
    R decode setup.source.crypto core =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction setup decode) core).run
        (AdaptiveCtxDynamicKnownKeys.initialReduction, AdaptiveCtxReceive.initialState) := by
  unfold R RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction
  rw [stack_run]
  simp only [AdaptiveCtxDynamicKnownKeys.wrapped, simulateQ_map, StateT.run_map, Functor.map_map]

section Family
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

local notation "FAMILY" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode

/-- The slot view of the attacker phase, observed through the network value and the tracker and simulated by the known-key reduction over the random-replay interpreter, is the slot view of the masked projected outcome of the ideal family run from the attacker-phase start state. -/
theorem compile_view (s : PqxdhRecordLiftInterface.Slot n) (publication : RegistrationNativeExperiment.Public) (bit : Bool) {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    (fun outcome => guardSome s outcome.1) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction setup decode)
          ((fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1.1,
            result.2.2)) <$>
            RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar
              candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
              erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work {} frontBefore closeBefore)).run
          (known, history) =
      slotView s publication <$> (maskOut (bad s) <$> Prod.map id project <$>
        (simulateQ (FAMILY bit) work).run ({}, (RegistrationNativeLedger.empty, (frontBefore, ((closeBefore, {}), (known, history)))))) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_run]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction
  rw [stack_run]
  simp only [AdaptiveCtxDynamicKnownKeys.wrapped, simulateQ_map, StateT.run_map, Functor.map_map]
  congr 1
  funext result
  exact slot_factor s publication result.1.1.1.1.1.1 result.1.1.1.1.1.2 result.1.1.1.1.2 result.1.1.1.2 result.1.1.2.1 result.1.1.2.2
    result.1.2 result.2

end Family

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
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)

local notation "SLOTCORE" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source
  ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  placeholder bounds

/-- The bit-free prefix of the per-slot client: the forwarded draws of the challenger prefix, of the key table and of the nonce table, then the key-free startup client. It takes no challenge bit. -/
noncomputable def prefixRun : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK ×
      RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.KeyTable (budget.cap 4 + budget.cap 5) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.NonceTable (budget.cap 4 + budget.cap 5) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.Result (budget.cap 4 + budget.cap 5) source) := do
  let p ← simulateQ PqxdhServerAuthCtxAmbient.coin (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t)
  let keys ← simulateQ PqxdhServerAuthCtxAmbient.coin
    ($ᵗ RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.KeyTable (budget.cap 4 + budget.cap 5))
  let nonces ← simulateQ PqxdhServerAuthCtxAmbient.coin
    ($ᵗ RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.NonceTable (budget.cap 4 + budget.cap 5))
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  pure (p, keys, nonces, initialized)

/-- The bit-dependent attacker phase of the per-slot client after its prefix: `none` after a failed startup, otherwise the attacker phase with challenge bit `bit`. -/
noncomputable def phase (bit : Bool)
    (reached : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK ×
      RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.KeyTable (budget.cap 4 + budget.cap 5) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.NonceTable (budget.cap 4 + budget.cap 5) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.Result (budget.cap 4 + budget.cap 5) source) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.Outcome A budget) :=
  match reached.2.2.2.1 with
  | none => pure none
  | some started =>
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack setup checks wire route source serverKeyId view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
      reached.1 (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf reached.2.1) reached.2.2.1 started.native
      reached.2.2.2.2

/-- The per-slot client is its bit-free prefix followed by the bit-dependent attacker phase: the prefix and the startup are the same program for both challenge bits. -/
theorem slotCore_split (bit : Bool) :
    SLOTCORE bit adversary previous budget t s =
      prefixRun setup wire route source ensureInit identityIndex serverKeyId budget t >>=
        phase setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
          writer placeholder bounds adversary previous budget t s bit := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws, prefixRun, phase, bind_assoc, pure_bind]
  rfl

/-- Cross form of the ideal guarded common law: for any two challenge bits, the slot view of the random run of the per-slot client has the same distribution. -/
theorem ideal_common_cross (decode : RawDecoder) (bit bit' : Bool) :
    guardSome s <$> R decode setup.source.crypto (SLOTCORE bit adversary previous budget t s) =ᵈ
      guardSome s <$> R decode setup.source.crypto (SLOTCORE bit' adversary previous budget t s) := by
  rw [slotCore_split, slotCore_split, R_reduction, R_reduction, Functor.map_map, Functor.map_map]
  refine bind_common _ _ _ _ _ _ fun reached state => ?_
  obtain ⟨p, keys, nonces, first, world⟩ := reached
  cases first with
  | none => exact EvalDistEq.rfl
  | some started =>
    obtain ⟨known, history⟩ := state
    unfold phase
    dsimp only
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack
    rw [compile_view, compile_view]
    apply EvalDistEq.map
    apply RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.family_common
    · rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · rfl

/-- Ideal guarded common law: for every target `t`, slot `s` and challenge bit, the slot view of the random run of the per-slot client has the same distribution as for challenge bit `false`. -/
theorem ideal_common (decode : RawDecoder) (bit : Bool) :
    guardSome s <$> R decode setup.source.crypto (SLOTCORE bit adversary previous budget t s) =ᵈ
      guardSome s <$> R decode setup.source.crypto (SLOTCORE false adversary previous budget t s) :=
  ideal_common_cross setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
    reservePeer reserveFrame erased helper writer placeholder bounds adversary previous budget t s decode bit false

end Client

#guard_full_output_values ideal_common includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.family_common,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_run, slot_factor, slotCore_split]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slotView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slotView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slot_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slot_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.R_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.R_reduction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.compile_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.compile_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.prefixRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.prefixRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slotCore_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.slotCore_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common_cross

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common
