-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate
/-! Actual dynamic Init publication uses its original World, owner/environment and stateful writer calls. The all-reply literal certificate follows the full publication controller, including failed writers and authentication branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle
open RegistrationNativeBeaconFrontend (Trusted)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Actual Init hash/Ed callbacks and the unreachable shared Server-sign refusal are World-only literal source programs. -/
theorem outgoing_world (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet
      (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup source index owner query) := by
  classical
  cases query with
  | inl query =>
    cases query with
    | hash request => exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _
    | sign request payload digest =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · apply RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _)
      intro recorded
      exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _
    · exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _

abbrev Spec := RegistrationNativePlatformGenericBundle.Spec E n KemSK
abbrev M (Value : Type) := RegistrationNativePlatformGenericBundle.M source Auxiliary
  (OracleComp (Spec (n := n) (E := E) (KemSK := KemSK))) Value

def Allowed : (Spec (n := n) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr _ => True

def Safe (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (Allowed (E := E) (KemSK := KemSK))

private theorem pure_safe (value : Value) : Safe (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem bind_safe
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next)
    (first : Safe work) (later : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

private theorem legacy_program (work : OracleComp (Trusted n KemSK) Value)
    (quiet : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK))) :
    (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := E)) work).AllQueriesSatisfy
      (Allowed (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    cases query with
    | inl query =>
      simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.trustedLift,
        allQueriesSatisfy_query_bind_iff]
      exact ⟨trivial, fun reply => ih reply (conditions.2 reply)⟩
    | inr query => exact False.elim conditions.1

private theorem legacy_safe (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) :
    Safe (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E)) work) :=
  fun owners environment => legacy_program _ (quiet owners environment)

private theorem writer_program (work : OracleComp (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) Value) :
    (simulateQ (RegistrationNativePlatformGenericBundle.writerLift (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (Allowed (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.writerLift,
      allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

/-- The complete actual Ready encoder uses only its stateful writer interface on every possible outcome. -/
theorem encoder_safe (view : registration.InitView) :
    Safe (RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E view) := by
  intro owners environment
  simp only [RegistrationNativePlatformGenericBundle.encoder, RegistrationNativePlatformGenericBundle.encoderWith,
    StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact writer_program _

attribute [local irreducible] registration.BeaconInitHash.resume registration.BeaconEd25519Signing.resume

private theorem continue_safe {Input : Type} (action : RustM Input)
    (next : Input → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))))
    (later : ∀ value, Safe (next value)) :
    Safe (RegistrationNativePlatformBeaconPublication.continueWith action next) := by
  cases action with
  | ok value => exact later value
  | fail error | div => exact pure_safe _

private theorem ready_safe (pending : registration.BeaconInitReady) :
    Safe (RegistrationNativePlatformBeaconPublication.ready
      (RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E) pending) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply continue_safe
  intro view
  exact bind_safe _ _ (encoder_safe view) (fun _ => pure_safe _)

section Publication
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
local notation "outgoing" => fun query => RegistrationNativePlatformGenericBundle.liftLegacy
  (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
    (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup source index owner query)
local notation "encode" => RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E

private theorem hash_safe (pending : registration.BeaconInitHash) :
    Safe (RegistrationNativePlatformBeaconPublication.fromHash outgoing encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply continue_safe
  intro request
  apply bind_safe _ _ (legacy_safe _ (outgoing_world setup index owner _))
  intro digest
  apply continue_safe
  intro effect
  cases effect with
  | Ready selected => exact ready_safe selected
  | _ => exact pure_safe _

private theorem ed_safe (pending : registration.BeaconEd25519Signing) :
    Safe (RegistrationNativePlatformBeaconPublication.fromEd outgoing encode pending) := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
  apply continue_safe
  intro request
  apply bind_safe _ _ (legacy_safe _ (outgoing_world setup index owner _))
  intro reply
  cases actual : pending.resume reply with
  | fail error | div => exact pure_safe _
  | ok effect => cases effect with
    | Ed25519SigningRequested next => exact ed_safe next
    | HashRequested next => exact hash_safe setup index owner next
    | _ => exact pure_safe _
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next actual

/-- The entire actual dynamic publication controller retains only the original literal World and stateful writer capabilities, on all success and failure branches. -/
theorem begin_safe (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    Safe (RegistrationNativePlatformBeaconPublication.begin outgoing encode control inputs coins pin) := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply continue_safe
  intro effect
  cases effect with
  | Ed25519SigningRequested selected => exact ed_safe setup index owner selected
  | _ => exact pure_safe _

private noncomputable def bundled (oneTime : PqxdhJointGapDh.ScalarBytes) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option (alloc.vec.Vec U8))) := do
  let published ← RegistrationNativePlatformBeaconPublication.begin outgoing encode
    ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
    RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
      (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
    let _ ← RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
      (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
    pure (.ok (some finished.encoded))

private theorem bundled_safe (oneTime : PqxdhJointGapDh.ScalarBytes) : Safe (bundled (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner oneTime) := by
  unfold bundled
  apply bind_safe _ _ (begin_safe setup index owner _ _ _ _)
  intro published
  cases published with
  | fail error | div => exact pure_safe _
  | ok published => cases published with
    | Err previous => exact pure_safe _
    | Ok finished =>
      apply bind_safe _ _ (legacy_safe _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _))
      intro updated
      apply bind_safe _ _ (legacy_safe _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _))
      intro advanced
      exact pure_safe _

end Publication

/-- The actual complete dynamic Bundle retains its World and writer-only certificate, including malformed state, source signing failure and writer refusal. -/
theorem bundle_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Safe (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := Auxiliary) E setup source index) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  apply bind_safe
  · intro owners environment
    simp only [StateT.run_get, StateT.run_pure]
    trivial
  · intro owners
    split
    · exact pure_safe _
    · rename_i owner found
      cases phaseEq : owner.phase with
      | fresh =>
        apply bind_safe _ _ (legacy_safe _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet _))
        intro oneTime
        convert bundled_safe (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner oneTime using 1
        unfold bundled
        dsimp only
        congr 1
        funext published
        cases published with
        | fail error | div => rfl
        | ok published => cases published <;> rfl
      | freshWithCoins scalar =>
        simp only [pure_bind]
        convert bundled_safe (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner scalar using 1
        unfold bundled
        congr 1
        funext published
        cases published with
        | fail error | div => rfl
        | ok published => cases published <;> rfl
      | initSent pending oneTime | established completed | aborted control =>
        exact pure_safe _

private theorem generic_query (query : (Spec (n := n) (E := E) (KemSK := KemSK)).Domain)
    (allowed : Allowed (E := E) (KemSK := KemSK) query) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source) query)).AllQueriesSatisfy
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  rcases query with (worldQuery | kemQuery) | writerQuery
  · simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  · exact False.elim allowed
  · simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

private theorem generic_program (work : OracleComp (Spec (n := n) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (Allowed (E := E) (KemSK := KemSK))) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source)) work)).AllQueriesSatisfy
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    exact allQueriesSatisfy_bind (generic_query query conditions.1) (fun reply => ih reply (conditions.2 reply))

/-- The complete current Bundle callback, including its actual get/body/get/put and stateful writer, has a source-derived literal certificate. -/
theorem program_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := source) (E := E) setup index)).AllQueriesSatisfy
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind]
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativeKemServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  · intro before
    apply allQueriesSatisfy_bind
    · exact generic_program _ (bundle_safe setup index before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))
    · intro result
      apply allQueriesSatisfy_bind
      · simp [RegistrationNativeKemServerInterface.get,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
      · intro current
        apply allQueriesSatisfy_bind
        · simp [RegistrationNativeKemServerInterface.put,
            RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
            RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
            RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
        · intro written
          exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.outgoing_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.outgoing_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.encoder_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.encoder_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.begin_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.begin_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal
