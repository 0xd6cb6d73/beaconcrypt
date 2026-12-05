-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFrontendSeed

/-! The actual entry callbacks share public frames and entry material while installation kernels are routed separately. Original lookup, memo, tail restoration and agreement effects retain every supported result; the internal relations are not final caller certificates. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The internal environment frame retains all original coordinates except the private entry table. -/
def entryFrame (before : State n mlSource KemSK P) : State n mlSource KemSK P :=
  { before with entries := fun _ => none }

/-- The internal coupling shares the complete frame and every memoized material44; it permits the two private seed halves to differ. -/
def EntryMaterialEq (first second : State n mlSource KemSK P) : Prop :=
  entryFrame first = entryFrame second ∧
    ∀ coordinate, (first.entries coordinate).map (fun output => (PqxdhDeploymentHiddenLayout.splitOutput output).1) =
      (second.entries coordinate).map (fun output => (PqxdhDeploymentHiddenLayout.splitOutput output).1)

/-- The original public/native state restoration never reads the private entry table. -/
theorem entry_native_eq (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    native roots first = native roots second := by
  calc
    native roots first = native roots (entryFrame first) := rfl
    _ = native roots (entryFrame second) := congrArg (native roots) related.1
    _ = native roots second := rfl

/-- Both modes use precisely the same original first-distinct-Message slot formula, including concrete overflow and literal branches. -/
theorem entry_slot_eq (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (hidden : Bool) (reference : Key) : slotOf hidden first reference = slotOf hidden second reference := by
  have same : first.inFlight = second.inFlight := congrArg (fun frame => frame.inFlight) related.1
  unfold slotOf
  rw [same]

/-- Actual literal computations and atom cache hits have the same material projection under the internal entry relation. -/
theorem entry_lookup_material
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second) (reference : Key) :
    (lookup source hmac first.entries reference).map (fun output => (PqxdhDeploymentHiddenLayout.splitOutput output).1) =
      (lookup source hmac second.entries reference).map (fun output => (PqxdhDeploymentHiddenLayout.splitOutput output).1) := by
  cases word : reference.word with
  | literal value => simp only [lookup, word]
  | atom => simpa only [lookup, word] using related.2 (message reference)

/-- The original presence decision takes the same hit/miss branch; this does not assert equality of the unused private seed bytes. -/
theorem entry_lookup_none
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second) (reference : Key) :
    lookup source hmac first.entries reference = none ↔ lookup source hmac second.entries reference = none := by
  constructor
  · intro missing
    cases found : lookup source hmac second.entries reference with
    | none => rfl
    | some output =>
      have same := entry_lookup_material source hmac first second related reference
      simp only [missing, found, Option.map_none, Option.map_some, reduceCtorEq] at same
  · intro missing
    cases found : lookup source hmac first.entries reference with
    | none => rfl
    | some output =>
      have same := entry_lookup_material source hmac first second related reference
      simp only [missing, found, Option.map_none, Option.map_some, reduceCtorEq] at same

/-- Every actual hit on one side has a hit with the same material on the other side, retaining the exact original Message alias. -/
theorem entry_lookup_pair
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second) (reference : Key)
    (output : PqxdhServerAuthKeySchedule.Output) (cached : lookup source hmac first.entries reference = some output) :
    ∃ other, lookup source hmac second.entries reference = some other ∧
      (PqxdhDeploymentHiddenLayout.splitOutput output).1 = (PqxdhDeploymentHiddenLayout.splitOutput other).1 := by
  have same := entry_lookup_material source hmac first second related reference
  cases found : lookup source hmac second.entries reference with
  | none => simp only [cached, found, Option.map_none, Option.map_some, reduceCtorEq] at same
  | some other =>
    refine ⟨other, rfl, ?_⟩
    exact Option.some.inj (by simpa only [cached, found, Option.map_some] using same)

private theorem remember_frame (key : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (before : State n mlSource KemSK P) :
    entryFrame (remember key output before) =
      { entryFrame before with inFlight := key :: (entryFrame before).inFlight } := by
  cases word : key.word <;> rfl

/-- Remembering outputs with the same actual material preserves the shared frame and material graph, regardless of either private seed and without a Message-injectivity premise. -/
theorem remember_entry_material (key : Key)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (firstOutput secondOutput : PqxdhServerAuthKeySchedule.Output)
    (same : (PqxdhDeploymentHiddenLayout.splitOutput firstOutput).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput secondOutput).1) :
    EntryMaterialEq (remember key firstOutput first) (remember key secondOutput second) := by
  constructor
  · rw [remember_frame, remember_frame]
    exact congrArg (fun frame : State n mlSource KemSK P => { frame with inFlight := key :: frame.inFlight }) related.1
  · intro coordinate
    cases word : key.word with
    | literal value => simpa only [remember, word] using related.2 coordinate
    | atom =>
      by_cases point : coordinate = message key
      · simp only [remember, word, point, Function.update_self, Option.map_some, same]
      · simpa only [remember, word, Function.update_of_ne point] using related.2 coordinate

/-- The non-presence tail is literally shared by related entry states. -/
theorem entry_tail_eq (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail second := by
  calc
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first =
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail (entryFrame first) := rfl
    _ = RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail (entryFrame second) :=
      congrArg RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail related.1
    _ = RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail second := rfl

/-- Writing the same actual reached tail retains both private memo tables and their material relation. -/
theorem leave_tail_entry_material (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (value : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    EntryMaterialEq
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens first value)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens second value) := by
  constructor
  · have normal (before : State n mlSource KemSK P) :
        entryFrame (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before value) =
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens (entryFrame before) value := rfl
    rw [normal, normal, related.1]
  · exact related.2

section Server
open BeaconcryptCore.Refinement
variable {E : Type} [primitive : AdapterSealPrimitive.Operations]

/-- The actual two entry-fed Server callbacks agree under their local material/frame relation and the known side's assigned-seed graph. The original source callback supplies the same public state on either side. -/
theorem server_entries_seed
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (control : pqxdh.ServerState) (reference : Key) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P)
    (output : PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (cached : lookup source hmac first.entries reference = some output)
    (received : reference ∈ first.inFlight) (assigned : slotOf true first reference = some slot)
    (graph : EntrySeedsAgree seeds first) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf true) source view failure allocation erased helper sign writer hmac second control reference initial).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf false) source view failure allocation erased helper sign writer hmac first control reference initial).run before := by
  obtain ⟨other, secondCached, same⟩ := entry_lookup_pair source hmac first second related reference output cached
  have secondAssigned : slotOf true second reference = some slot := by
    rw [← entry_slot_eq first second related true reference]
    exact assigned
  rw [hidden_server_callback_material source view failure allocation erased helper sign writer hmac second first
    control reference initial before other output slot secondCached cached secondAssigned assigned same.symm]
  exact server_callback_seed source view failure allocation erased helper sign writer seeds hmac first control reference initial
    before output slot cached received assigned graph

end Server

/-- The actual Beacon entry lookup feeds the same material into the complete postTail path, while the known side's internal seed graph supplies the kernel for the shared hidden slot. -/
theorem beacon_entries_post_seed {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (output : PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (cached : lookup setup.source setup.hmac first.entries ready.reference = some output)
    (received : ready.reference ∈ first.inFlight) (assigned : slotOf true first ready.reference = some slot)
    (graph : EntrySeedsAgree seeds first) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (some slot) setup wire index owner
        (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.entries (.ok (some ready)))).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner
        (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries (.ok (some ready)))).run before := by
  obtain ⟨other, secondCached, same⟩ := entry_lookup_pair setup.source setup.hmac first second related ready.reference output cached
  have atom : ready.reference.word = .atom := by
    cases word : ready.reference.word with
    | literal bytes => simp only [slotOf, word, reduceCtorEq] at assigned
    | atom => rfl
  have actualSeed := graph ready.reference received output
    (by simpa only [lookup, atom] using cached) slot assigned
  have outputEq : PqxdhDeploymentHiddenLayout.joinOutput (PqxdhDeploymentHiddenLayout.splitOutput other).1
      (seeds slot) = output := by
    rw [← same, ← actualSeed]
    exact PqxdhDeploymentHiddenLayout.join_split output
  have actual := beacon_posttail_seed seeds slot setup wire index owner (.ok (some ready))
    (PqxdhDeploymentHiddenLayout.splitOutput other).1 (PqxdhDeploymentHiddenLayout.splitOutput other).2 before
  rw [PqxdhDeploymentHiddenLayout.join_split, outputEq] at actual
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf,
    cached, secondCached] using actual

/-- The actual ready-query branch of the original Finish handler has the same public reply and shared frame under materialization; each private entry table remains attached to its own state. -/
theorem finish_ready_entry_seed {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (first second : State n mlSource KemSK P) (related : EntryMaterialEq first second)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (output : PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (cached : lookup setup.source setup.hmac first.entries ready.reference = some output)
    (received : ready.reference ∈ first.inFlight) (assigned : slotOf true first ready.reference = some slot)
    (graph : EntrySeedsAgree seeds first) :
    (fun result => (result.1, entryFrame result.2)) <$>
      simulateQ (seedEffects seeds)
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
          (slotOf true) setup.hmac old setup wire index packet (.inr (owner, oneTime, .inr (.ok (some ready))))).run second) =
      (fun result => (result.1, entryFrame result.2)) <$>
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
          (slotOf false) setup.hmac old setup wire index packet (.inr (owner, oneTime, .inr (.ok (some ready))))).run first) := by
  have secondAssigned : slotOf true second ready.reference = some slot := by
    rw [← entry_slot_eq first second related true ready.reference]
    exact assigned
  have actual := beacon_entries_post_seed setup wire seeds first second related index owner ready
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first) output slot cached received assigned graph
  change (fun result => (result.1, entryFrame result.2)) <$>
    simulateQ (seedEffects seeds)
      ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens second result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot (slotOf true) second (.ok (some ready)))
          setup wire index owner (.ok (some ready))
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.entries (.ok (some ready)))).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail second)) = _
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot, secondAssigned]
  rw [← entry_tail_eq first second related, simulateQ_map, actual]
  change _ = (fun result => (result.1, entryFrame result.2)) <$>
    ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens first result.2)) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none
        setup wire index owner (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries (.ok (some ready)))).run
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first))
  simp only [Functor.map_map]
  apply congrArg (fun observe => observe <$>
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none
      setup wire index owner (.ok (some ready))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries (.ok (some ready)))).run
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first))
  funext result
  exact congrArg (fun frame => (result.1, frame)) (leave_tail_entry_material first second related result.2).1.symm

section HiddenMaterial
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (runFrontend postTail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (opening settle descriptor)

private theorem hidden_settle_replace (slot : Slot n) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (kernel : ConcreteRatchetKernel)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (before : Tail n mlSource KemSK P) :
    (runFrontend (some slot) (settle index owner (RegistrationBeaconSeed.replace kernel opened))
      (settle_quiet index owner _)).run before =
      (runFrontend (some slot) (settle index owner opened) (settle_quiet index owner opened)).run before := by
  cases opened with
  | fail error => rfl
  | div => rfl
  | ok value => cases value with
    | Err aborted => rfl
    | Ok completed =>
      change (runFrontend (some slot) (RegistrationNativePlatformBeaconFinish.install index owner {completed with kernel}) _).run before =
        (runFrontend (some slot) (RegistrationNativePlatformBeaconFinish.install index owner completed) _).run before
      rw [beacon_install_world, beacon_install_world]
      rfl

/-- The complete hidden Beacon post callback depends only on the entry material at its assigned slot. All readiness, opening and installation failures retain their original effects and replies. -/
theorem hidden_beacon_posttail_material {I : Type} {base : OracleSpec I} (slot : Slot n)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (material : PqxdhDeploymentHiddenLayout.Material) (first second : PqxdhRecordLiftSeed.Seed)
    (before : Tail n mlSource KemSK P) :
    (postTail (some slot) setup wire index owner ready
      (some (PqxdhDeploymentHiddenLayout.joinOutput material second))).run before =
      (postTail (some slot) setup wire index owner ready
        (some (PqxdhDeploymentHiddenLayout.joinOutput material first))).run before := by
  cases ready with
  | fail error => rfl
  | div => rfl
  | ok found => cases found with
    | none => rfl
    | some ready =>
      let firstOpen := opening (n := n) (mlSource := mlSource) setup wire (descriptor ready)
        (PqxdhDeploymentHiddenLayout.joinOutput material first)
      let secondOpen := opening (n := n) (mlSource := mlSource) setup wire (descriptor ready)
        (PqxdhDeploymentHiddenLayout.joinOutput material second)
      let replace := RegistrationBeaconSeed.replace (PqxdhRecordLiftWorld.kernel .beacon second)
      let finish := settle (n := n) (KemSK := KemSK) index owner
      have firstQuiet : Quiet firstOpen := opening_quiet _ _ _ _
      have secondQuiet : Quiet secondOpen := opening_quiet _ _ _ _
      have finishQuiet : ∀ opened, Quiet (finish opened) := settle_quiet index owner
      have same : secondOpen = replace <$> firstOpen := opening_seed_replace setup wire _ material first second
      have mappedQuiet : Quiet (replace <$> firstOpen) := same ▸ secondQuiet
      change (runFrontend (some slot) (secondOpen >>= finish)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _ secondQuiet finishQuiet)).run before =
        (runFrontend (some slot) (firstOpen >>= finish)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _ firstQuiet finishQuiet)).run before
      rw [run_frontend_bind (some slot) secondOpen finish secondQuiet finishQuiet before,
        run_frontend_bind (some slot) firstOpen finish firstQuiet finishQuiet before,
        run_frontend_congr (some slot) secondOpen (replace <$> firstOpen) secondQuiet mappedQuiet same before,
        run_frontend_map (some slot) firstOpen replace firstQuiet mappedQuiet before, bind_map_left]
      apply bind_congr
      intro opened
      exact hidden_settle_replace slot index owner _ opened.1 opened.2

end HiddenMaterial

/-- The original environment coin compiler cannot inspect or install a private seed; every actual coin and adaptive continuation remains literal. -/
theorem coins_seed_neutral {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : ProbComp A) :
    simulateQ (seedEffects seeds) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      simulateQ_bind, simulateQ_spec_query, RegistrationWorldCoinCompiler.envCoin, seedEffects]
    exact bind_congr ih

private theorem tail_simulation_seed {S I A : Type} {spec : OracleSpec I}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (impl : QueryImpl spec (StateT S
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (head : ∀ query before,
      simulateQ (seedEffects seeds) ((impl query).run before) = (impl query).run before)
    (work : OracleComp spec A) (before : S) :
    simulateQ (seedEffects seeds) ((simulateQ impl work).run before) = (simulateQ impl work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [head query before]
    exact bind_congr fun result => ih result.1 result.2

section Agreement
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The exact Server old agreement callback has only its original local probability computation and emitted coins. No provider phase or role-arrival premise is required. -/
theorem agreement_server_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (identity : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation identity
        selected pairs publicKey challenge exposed query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation identity
        selected pairs publicKey challenge exposed query).run before := by
  exact coins_seed_neutral seeds _

private theorem kernel_beacon_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query).run before := by
  rcases query with (classical | routed) | root
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
      StateT.run_lift, bind_pure_comp, simulateQ_map, coins_seed_neutral]
  · cases routed with
    | inl pool => exact coins_seed_neutral seeds _
    | inr key =>
      cases exposed with
      | false =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
          Bool.false_eq_true, reduceIte, StateT.run_lift, bind_pure_comp, simulateQ_map, coins_seed_neutral]
      | true => exact coins_seed_neutral seeds _
  · rfl

/-- The exact Beacon old agreement callback retains its journal append and every original provider/pool/classical branch. Its emitted program is coin-only; no equality with a native worldTail sampler is assumed. -/
theorem agreement_beacon_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query).run before := by
  exact tail_simulation_seed seeds _ (kernel_beacon_seed setup selected pairs publicKey challenge exposed seeds owner oneTime) _ _

end Agreement

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFrame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFrame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMaterialEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMaterialEq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMaterialEq excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_native_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_native_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_native_eq excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_slot_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_slot_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_slot_eq excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_material

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_material excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_none includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_pair

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_pair includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_material

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_material excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_tail_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_tail_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_tail_eq excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_material

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_material excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_entries_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_entries_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_entries_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_callback_seed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_entries_post_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_entries_post_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_entries_post_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_posttail_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_ready_entry_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_ready_entry_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_ready_entry_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_entries_post_seed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_seed_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_seed_neutral

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_seed_neutral excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_server_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_server_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_server_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_seed_neutral]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_beacon_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_beacon_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_beacon_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_seed_neutral]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_posttail_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_posttail_material

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_posttail_material includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_seed_replace,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world]
