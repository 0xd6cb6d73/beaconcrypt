-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformServerRestrictedService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice
/-! Current initial publication and installation use the same restricted World effects and ordinary CTX cache. Known material executes the original literal source compiler without a nonce filter. Only the selected hidden reference invokes the nonce-rejecting selected component; its command contains the slot, nonce and independent seed, with no selected key. The native signing-receipt state remains intact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
variable {n : Nat} {P E A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

abbrev Spec (n : Nat) := EnvEffects n + AdaptiveCtxDynamicKnownKeys.Spec

def ctx : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp (Spec n)) := fun query => (Spec n).query (.inr query)

def world : QueryImpl (EnvEffects n) (OracleComp (Spec n)) := fun query => (Spec n).query (.inl query)

/-- Public hash calls enter the same CTX cache; all remaining restricted effects keep their original native branch. -/
noncomputable def effects : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (OracleComp (Spec n))
  | .inl (.inr (.hash bytes)) => simulateQ ctx (PqxdhServerAuthCtxAmbient.hash bytes)
  | .inl effect => (Spec n).query (.inl effect)
  | .inr coin => simulateQ ctx (PqxdhServerAuthCtxAmbient.coin coin)

noncomputable def lower (work : StateT A (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) P) :
    StateT A (OracleComp (Spec n)) P := fun before => simulateQ effects (work.run before)

def external (work : StateT P ProbComp A) : StateT (PublicState P) ProbComp A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

/-- Every hash emitted by an actual source record or publication uses the ordinary component's single shared public-hash interface. -/
theorem hash_effect (bytes : Pqxdh.Bytes) :
    effects (n := n) (.inl (.inr (.hash bytes))) = simulateQ ctx (PqxdhServerAuthCtxAmbient.hash bytes) := rfl

/-- Original external random draws remain external component coins. -/
theorem external_coin (coin : unifSpec.Domain) :
    effects (n := n) (.inr coin) = simulateQ ctx (PqxdhServerAuthCtxAmbient.coin coin) := rfl

/-- Source continuation order and persistent state survive the combined cache/World embedding exactly. -/
theorem lower_bind {B S : Type} (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (next : A → StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) B) :
    lower (work >>= next) = (lower work >>= fun value => lower (next value)) := by
  funext before
  simp only [lower, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def known (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) :
    StateT (PublicState P) (OracleComp (Spec n)) (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) :=
  lower (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial (.known output))

noncomputable def other (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (knownKey : CtxRomAuth.CtxKey) :
    StateT (PublicState P) (OracleComp (Spec n)) (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) :=
  lower (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial
    (.hidden ⟨reference.slot, (knownKey, reference.nonce)⟩))

noncomputable def selected (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) :
    StateT (PublicState P) (OracleComp (Spec n)) (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := do
  let completed ← fun before => simulateQ ctx
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
      (fun bytes size => external (allocation bytes size)) (fun request => external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
      initial placeholder reference.nonce RegistrationBoundPublication.fixedSeed).run before)
  match completed with
  | none => pure none
  | some completed =>
    let published ← RegistrationNativePlatformServerPublication.continueResult completed fun response =>
      lower (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
        (RegistrationNativePlatformPublicationCompiler.program response))
    let installed ← StateT.lift (simulateQ world
      (RegistrationHiddenInstall.after control reference.slot published))
    pure (some installed)

noncomputable def branch (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) : Choice n →
    StateT (PublicState P) (OracleComp (Spec n)) (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))))
  | .known output => some <$> known source view failure allocation erased helper sign writer control initial output
  | .hidden reference =>
    if reference.slot.val = selectedSlot then selected source allocation helper sign writer control initial reference placeholder
    else some <$> other source view failure allocation erased helper sign writer control initial reference (knownKeys reference.slot.val)

/-- A known source branch is the literal current fallible record/publication/install compiler, without any added nonce rejection. -/
theorem known_source (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) :
    known (n := n) source view failure allocation erased helper sign writer control initial output =
      lower (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
        control initial (.known output)) := rfl

/-- The selected known-key table cell can be replaced by any dummy without changing any executable stage branch. -/
theorem selected_cell_erased (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : Choice n) :
    branch source view failure allocation erased helper sign writer selectedSlot (Function.update knownKeys selectedSlot replacement)
      control initial placeholder choice =
      branch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice := by
  cases choice with
  | known output => rfl
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [branch, ite_eq_left same]
    · simp only [branch, ite_eq_right same, Function.update_of_ne same]

/-- The added stop bit is private analysis state and never replaces a native failure or divergence. -/
noncomputable def dispatch (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) :
    StateT (PublicState P × Bool) (OracleComp (Spec n)) (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) :=
  fun before => (fun result => match result.1 with
    | none => (.ok (.Err control), (result.2, true))
    | some actual => (actual, (result.2, before.2))) <$>
      (branch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice).run before.1

noncomputable def admitted (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (demand : RegistrationNativeRelatedFamily.Message →
      StateT (PublicState P × Bool) (OracleComp (Spec n)) (Option (Choice n)))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (message : RegistrationNativeRelatedFamily.Message) :
    StateT (PublicState P × Bool) (OracleComp (Spec n)) (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := do
  match ← demand message with
  | none => pure (.ok (.Err control))
  | some choice => dispatch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice

/-- The entire known source branch preserves its actual native result and both original receipt/platform coordinates; it cannot trigger the new nonce stop. -/
theorem dispatch_known (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (output : PqxdhServerAuthKeySchedule.Output) (before : PublicState P × Bool) :
    (dispatch (n := n) source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder (.known output)).run before =
      (fun result => (result.1, (result.2, before.2))) <$>
        (known (n := n) source view failure allocation erased helper sign writer control initial output).run before.1 := by
  dsimp only [dispatch, branch, StateT.run]
  rw [map_apply, Functor.map_map]

/-- A supported actual stage preserves an earlier stop mark through every native outcome. -/
theorem dispatch_monotone (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (before : PublicState P × Bool)
    (result : RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)) × (PublicState P × Bool))
    (supported : result ∈ support ((dispatch source view failure allocation erased helper sign writer selectedSlot knownKeys
      control initial placeholder choice).run before)) (marked : before.2 = true) : result.2.2 = true := by
  simp only [dispatch, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  cases actual.1 with
  | none => rfl
  | some value => exact marked

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler






/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.hash_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.hash_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected_cell_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected_cell_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch_monotone
