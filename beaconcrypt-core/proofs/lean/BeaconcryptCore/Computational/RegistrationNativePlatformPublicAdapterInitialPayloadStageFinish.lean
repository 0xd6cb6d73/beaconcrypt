-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconReferenceFinish
import BeaconcryptCore.Computational.RegistrationBeaconReferenceCaps
/-! The current corrected Finish consumes its pending owner before authentication and runs the literal reference preparation before material is requested. The masked completion is attached only at that source cut. Authentication, malformed responses, native failure and terminal owner consumption remain in the actual controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
open PqxdhServerAuthExperiment (Setup)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {ι KemSK Auxiliary : Type} {base : OracleSpec ι} {n : Nat}
variable {A : Type}

abbrev OriginalSpec (n : Nat) (KemSK : Type) := RegistrationBeaconReferenceCompiler.Spec n KemSK
abbrev OriginalM (n : Nat) (KemSK Auxiliary : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationBeaconReferenceCompletion.M (target := OriginalSpec n KemSK) (Auxiliary := Auxiliary) source

abbrev PrefixInput (n : Nat) (KemSK : Type) :=
  { query : (OriginalSpec n KemSK).Domain // ¬ RegistrationBeaconReferenceCaps.IsDemand query }

def PrefixSpec (n : Nat) (KemSK : Type) : OracleSpec (PrefixInput n KemSK) :=
  fun query => (OriginalSpec n KemSK).Range query.1

/-- Old material requests are excluded from the executable prefix interface. -/
def compilePrefix : QueryImpl (OriginalSpec n KemSK) (OracleComp (PrefixSpec n KemSK))
  | .inl message => (PrefixSpec n KemSK).query ⟨.inl message, by simp only [RegistrationBeaconReferenceCaps.IsDemand, not_false_eq_true]⟩
  | .inr (.inl (.inl _message)) => pure none
  | .inr (.inl (.inr common)) => (PrefixSpec n KemSK).query ⟨.inr (.inl (.inr common)), by simp only [RegistrationBeaconReferenceCaps.IsDemand, not_false_eq_true]⟩
  | .inr (.inr kem) => (PrefixSpec n KemSK).query ⟨.inr (.inr kem), by simp only [RegistrationBeaconReferenceCaps.IsDemand, not_false_eq_true]⟩

def prefixInterpreter {m : Type → Type} [Monad m] (implementation : QueryImpl (OriginalSpec n KemSK) m) :
    QueryImpl (PrefixSpec n KemSK) m := fun query => implementation query.1

/-- Suppressing an impossible material leaf preserves every actual preparation reply and continuation. -/
theorem prefix_source {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (OriginalSpec n KemSK) m) (work : OracleComp (OriginalSpec n KemSK) A)
    (free : work.IsQueryBoundP (RegistrationBeaconReferenceCaps.IsDemand (KemSK := KemSK)) 0) :
    simulateQ (prefixInterpreter implementation) (simulateQ compilePrefix work) = simulateQ implementation work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at free
    have excluded := free.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query]
    have leaf : simulateQ (prefixInterpreter implementation) (compilePrefix query) = implementation query := by
      rcases query with message | ((message | common) | kem)
      · simp only [compilePrefix, simulateQ_spec_query, prefixInterpreter]
      · exact (excluded trivial).elim
      · simp only [compilePrefix, simulateQ_spec_query, prefixInterpreter]
      · simp only [compilePrefix, simulateQ_spec_query, prefixInterpreter]
    rw [leaf]
    apply bind_congr
    intro reply
    exact ih reply (by simpa using free.2 reply)

/-- Actual response authentication and agreement preparation use no material reply, derived from their source program. -/
theorem preparation_source {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (OriginalSpec n KemSK) m)
    (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (packet : Option registration.ResponsePacket) (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    simulateQ (prefixInterpreter implementation)
      (simulateQ compilePrefix (((RegistrationBeaconReferenceCompiler.finishPreparation setup source packet).run owner).run env)) =
      simulateQ implementation (((RegistrationBeaconReferenceCompiler.finishPreparation setup source packet).run owner).run env) :=
  prefix_source implementation _ (RegistrationBeaconReferenceCaps.preparation_free setup source packet owner env)

abbrev Spec (n : Nat) (KemSK : Type) := PrefixSpec n KemSK +
  RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n

def prefixEmbedding : QueryImpl (PrefixSpec n KemSK) (OracleComp (Spec n KemSK)) :=
  fun query => (Spec n KemSK).query (.inl query)

def stage : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)
    (OracleComp (Spec n KemSK)) := fun query => (Spec n KemSK).query (.inr (.inr query))

def demand (message : RegistrationNativeRelatedFamily.Message) :
    OracleComp (Spec n KemSK) (Option (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)) :=
  (Spec n KemSK).query (.inr (.inl message))

noncomputable def environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (OracleComp (Spec n KemSK)) :=
  fun query => simulateQ stage (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query)

noncomputable def prepared (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n KemSK))
      (RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationBeaconReferenceRoot.Ready)) := fun owner env =>
  simulateQ prefixEmbedding (simulateQ compilePrefix
    (((RegistrationBeaconReferenceCompiler.finishPreparation setup source packet).run owner).run env))

noncomputable def complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) {source : RegistrationNativeMldsa.Source}
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n KemSK)) (RustM (Option Pqxdh.Bytes)) := do
  match ← StateT.lift (StateT.lift (demand ready.reference)) with
  | none => RegistrationNativePlatformBeaconMaterialFrontend.abort environment owner *> pure (.ok none)
  | some choice =>
      fun current env =>
        simulateQ stage (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch
          crypto writer selectedSlot knownKeys owner ready choice).run current).run env)

noncomputable def after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) {source : RegistrationNativeMldsa.Source}
    (owner : SelectedOwner source) : RustM (Option RegistrationBeaconReferenceRoot.Ready) →
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n KemSK)) (RustM (Option Pqxdh.Bytes))
  | .fail error => RegistrationNativePlatformBeaconMaterialFrontend.abort environment owner *> pure (.fail error)
  | .div => RegistrationNativePlatformBeaconMaterialFrontend.abort environment owner *> pure .div
  | .ok none => RegistrationNativePlatformBeaconMaterialFrontend.abort environment owner *> pure (.ok none)
  | .ok (some ready) => complete crypto writer selectedSlot knownKeys owner ready

/-- The private material service is reached only after literal current response authentication and reference preparation. -/
noncomputable def finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (source : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n KemSK)) (RustM (Option Pqxdh.Bytes)) := do
  let owner ← get
  match owner.phase with
  | .initSent pending _ => match pending.aborted_state with
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok _ => do
        let result ← prepared setup source packet
        RegistrationBeaconReferenceCompiler.Preparation.after (pure (.ok none))
          (after setup.source wire.frameWrite selectedSlot knownKeys owner) result
  | _ => pure (.ok none)

/-- The executable completion cannot inspect the selected known-key table cell, for any incoming frame or material reply. -/
theorem complete_selected_cell (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    {source : RegistrationNativeMldsa.Source} (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) :
    complete (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) crypto writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) owner ready =
      complete crypto writer selectedSlot knownKeys owner ready := by
  simp only [complete, RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected_cell_erased]

theorem after_selected_cell (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    {source : RegistrationNativeMldsa.Source} (owner : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) :
    after (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) crypto writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) owner result =
      after crypto writer selectedSlot knownKeys owner result := by
  cases result with
  | fail error | div => rfl
  | ok ready => cases ready with
    | none => rfl
    | some ready => exact complete_selected_cell crypto writer selectedSlot knownKeys replacement owner ready

/-- Authentication-dependent selection, malformed inputs and every terminal branch share the same selected-key erasure. -/
theorem finish_selected_cell (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (source : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) :
    finish (n := n) (Auxiliary := Auxiliary) setup wire selectedSlot (Function.update knownKeys selectedSlot replacement) source packet =
      finish setup wire selectedSlot knownKeys source packet := by
  have same : after (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) setup.source wire.frameWrite selectedSlot
      (Function.update knownKeys selectedSlot replacement) (source := source) =
      after setup.source wire.frameWrite selectedSlot knownKeys := by
    funext owner result
    exact after_selected_cell setup.source wire.frameWrite selectedSlot knownKeys replacement owner result
  simp only [finish, same]

/-- The preparation interface cannot request the old reply containing initial key32. -/
theorem material_blocked (message : RegistrationNativeRelatedFamily.Message) :
    compilePrefix (n := n) (KemSK := KemSK) (.inr (.inl (.inl message))) = pure none := rfl

noncomputable def factored (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) :
    OriginalM n KemSK Auxiliary source (RustM (Option Pqxdh.Bytes)) := do
  let owner ← get
  match owner.phase with
  | .initSent pending _ => match pending.aborted_state with
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok _ => do
        let prepared ← RegistrationBeaconReferenceCompiler.finishPreparation setup source packet
        RegistrationBeaconReferenceCompiler.Preparation.after (pure (.ok none)) (RegistrationNativePlatformBeaconContinuation.afterPrepared setup.source wire.frameWrite owner) prepared
  | _ => pure (.ok none)

/-- The actual current source Finish factors at preparation without changing its consumption/authentication/failure behavior. -/
theorem factor (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) :
    factored (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup wire source packet =
      RegistrationNativePlatformBeaconReferenceFinish.finish setup wire source packet := by
  funext owner env
  change (((factored setup wire source packet).run owner).run env) =
    (((RegistrationNativePlatformBeaconReferenceFinish.finish setup wire source packet).run owner).run env)
  simp only [factored, RegistrationNativePlatformBeaconReferenceFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : owner.phase with
  | fresh | freshWithCoins scalar | established completed | aborted aborted => rfl
  | initSent pending oneTime =>
    cases moved : pending.aborted_state with
    | fail error | div => simp only [moved]
    | ok aborted =>
      simp only [RegistrationBeaconReferenceCompiler.finishPreparation, StateT.run_bind, StateT.run_get,
        pure_bind, phase, moved, StateT.run_set, StateT.run_modify]
      simp only [bind_assoc]
      apply bind_congr
      rintro ⟨⟨authenticated, current⟩, afterEnv⟩
      cases authenticated with
      | fail error | div => rfl
      | ok value => cases value with
        | Err previous => cases previous <;> rfl
        | Ok accepted =>
          simp only [RegistrationNativePlatformBeaconPhase.phase, StateT.run_bind, StateT.run_lift,
            bind_pure_comp, bind_map_left]
          simp only [StateT.run_map, bind_map_left, RegistrationBeaconReferenceCompiler.Preparation.after_ofResult]
          simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefix_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.preparation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.preparation_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.material_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.material_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factor
