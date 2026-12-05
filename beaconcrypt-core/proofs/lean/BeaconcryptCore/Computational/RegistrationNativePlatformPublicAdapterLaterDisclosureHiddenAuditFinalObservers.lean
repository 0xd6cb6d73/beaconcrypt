-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTracePresence

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Exact LR and APP record-view equality from the original decorated run and internally derived observed-handle presence. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}


open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativeRecordPackage (View)

/-- The Ghost observation is a function of its original decorated outcome. Its dummy frame/raw fields are ignored by the approved observer class. -/
noncomputable def computedGhostObserve {Value : Type}
    (observe : View n (EA n mlSource KemSK P) Value → Bool)
    (outcome : Outcome (EA n mlSource KemSK P × Log n) Value) : Bool :=
  observe (ghostView (slotTraceView (outcome, fun _ => none)))

private theorem erase_public_result {E L Value : Type} (view : View n (E × L) Value) :
    (eraseView view).result.map (fun finished => finished.2.1) = view.result.map (fun finished => finished.2.1) := by
  rcases view with ⟨outcome, produced, raw, slots⟩
  cases outcome <;> rfl

/-- Erasing only instrumentation preserves the original physical observer's permitted public-result/slot interface. -/
theorem erase_reads_slots {E L Value : Type}
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n E Value → Bool) (reads : ReadsSlotPresence handles observe) :
    ReadsSlotPresence handles (fun view : View n (E × L) Value => observe (eraseView view)) := by
  intro first second same presence
  apply reads (eraseView first) (eraseView second)
  · simpa only [erase_public_result] using same
  · intro inner found handle observed
    exact presence inner (by simpa only [erase_public_result] using found) handle observed

/-- The approved observer ignores the erased private output memo; computed Ghost slots and the public result remain literal. -/
theorem computed_ghost_frame {Value : Type}
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n (EA n mlSource KemSK P) Value → Bool) (reads : ReadsSlotPresence handles observe)
    (outcome : Outcome (EA n mlSource KemSK P × Log n) Value) :
    computedGhostObserve observe (decoratedFrame outcome) = computedGhostObserve observe outcome := by
  apply reads
  · cases outcome <;> rfl
  · intro inner found handle observed
    cases outcome <;> rfl

/-- A real known Ghost observation is exactly the same outcome function under the original guarded source. No private-log observer is claimed to read physical slots. -/
theorem ghost_observer_source {ι Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome (EA n mlSource KemSK P × Log n) Value))
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n (EA n mlSource KemSK P) Value → Bool) (reads : ReadsSlotPresence handles observe) :
    observe <$> ghostReal setup codec route work = computedGhostObserve observe <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run' PqxdhRecordLiftWorld.initial := by
  have factor (view : View n (EA n mlSource KemSK P × Log n) Value) :
      observe (ghostView view) = computedGhostObserve observe view.result := by
    rcases view with ⟨outcome, produced, raw, slots⟩
    apply reads
    · cases outcome <;> rfl
    · intro inner found handle observed
      cases outcome <;> rfl
  rw [ghostReal, Functor.map_map]
  calc
    _ = computedGhostObserve observe <$> (View.result <$> RegistrationNativeRecordViewCrypto.real setup codec route work) := by
      rw [Functor.map_map]
      congr 1
      funext view
      exact factor view
    _ = _ := by
      rw [RegistrationNativeRecordViewCrypto.real_result_source]
      rfl

/-- The erased physical observer reads the literal actual trace under the SAME original decorated World program. -/
theorem physical_observer_trace_source {ι Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome (EA n mlSource KemSK P × Log n) Value))
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n (EA n mlSource KemSK P) Value → Bool) (reads : ReadsSlotPresence handles observe) :
    observe <$> RegistrationNativeRecordViewCrypto.real setup codec route (eraseOutcome <$> work) =
      (fun result => observe (eraseView (slotTraceView (result.1, result.2.1)))) <$>
        (simulateQ (tracedWorld setup codec route) work).run ((fun _ => none), PqxdhRecordLiftWorld.initial) := by
  rw [real_map, Functor.map_map]
  change (fun view => observe (eraseView view)) <$> RegistrationNativeRecordViewCrypto.real setup codec route work = _
  rw [real_slot_trace setup codec route work handles (fun view => observe (eraseView view)) (erase_reads_slots handles observe reads)]
  rw [traced_world_program_source, Functor.map_map]

/-- The locally supplied observed-handle relation turns the actual physical trace observation into the computed Ghost observation at the SAME supported run. This generic internal rule retains its relation explicitly. -/
theorem physical_observer_computed_source {ι Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome (EA n mlSource KemSK P × Log n) Value))
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n (EA n mlSource KemSK P) Value → Bool) (reads : ReadsSlotPresence handles observe)
    (presence : ∀ result ∈ support ((simulateQ (tracedWorld setup codec route) work).run
        ((fun _ => none), PqxdhRecordLiftWorld.initial)),
      ∀ inner, result.1.map (fun finished => finished.2.1) = some inner → ∀ handle, handles inner handle →
        (((ghostSlotPublic result.1).2 handle).isSome ↔ (result.2.1 handle).isSome)) :
    observe <$> RegistrationNativeRecordViewCrypto.real setup codec route (eraseOutcome <$> work) =
      computedGhostObserve observe <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run'
        PqxdhRecordLiftWorld.initial := by
  rw [physical_observer_trace_source setup codec route work handles observe reads]
  calc
    _ = (fun result => computedGhostObserve observe result.1) <$>
        (simulateQ (tracedWorld setup codec route) work).run ((fun _ => none), PqxdhRecordLiftWorld.initial) := by
      rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply bind_congr_of_forall_mem_support _
      intro result reached
      change (pure (observe (eraseView (slotTraceView (result.1, result.2.1)))) : ProbComp Bool) =
        pure (computedGhostObserve observe result.1)
      apply congrArg (pure : Bool → ProbComp Bool)
      apply reads
      · cases result.1 <;> rfl
      · intro inner found handle observed
        have publicResult := erase_public_result (slotTraceView (result.1, result.2.1))
        have related := presence result reached inner (publicResult.symm.trans found) handle observed
        cases equation : result.1 <;>
          simpa only [eraseView, slotTraceView, ghostView, ghostSlotPublic, equation] using related.symm
    _ = _ := by
      have erased := traced_world_original_source setup codec route work (fun _ => none) PqxdhRecordLiftWorld.initial
      have mapped := congrArg (fun computation => (fun result => computedGhostObserve observe result.1) <$> computation) erased
      simpa only [StateT.run'_eq, Functor.map_map] using mapped

/-- The binding unused-seed audit after the proved no-repeat and exact kernel/source/observed-slot laws: no transition can set its flag. It depends on neither observer winning/filter/claim nor post computation. -/
def audit {accept capacity : Nat} (_target : Fin accept × Fin capacity) : ProbComp Bool := pure false

/-- The declared audit has only the literal false supported result. -/
theorem audit_never_true {accept capacity : Nat} (target : Fin accept × Fin capacity)
    (bit : Bool) (supported : bit ∈ support (audit target)) : bit = false := by
  simpa only [audit, mem_support_pure_iff] using supported

/-- Every supported original post computation followed by the declared audit still has false flag. This is a support statement, so failing or nonreturning post computations require no losslessness premise. -/
theorem audit_post_free {accept capacity : Nat} {A : Type} (target : Fin accept × Fin capacity)
    (post : ProbComp A) (bit : Bool) (supported : bit ∈ support (post >>= fun _ => audit target)) : bit = false := by
  rw [mem_support_bind_iff] at supported
  obtain ⟨value, _, audited⟩ := supported
  exact audit_never_true target bit audited

/-- The exact prescribed audit event has zero probability. -/
theorem audit_probability_zero {accept capacity : Nat} (target : Fin accept × Fin capacity) :
    Pr{let bit ← audit target}[bit = true] = 0 := by
  simp only [audit, prEvent_pure, Bool.false_eq_true, ite_false]

/-- Final until-bad algebra uses the checked generic probability helper with false bad predicates after exact observer equality. No new run coupling, event or premise is introduced. -/
theorem audit_bound_of_eq {accept capacity : Nat} (target : Fin accept × Fin capacity)
    (left right : ProbComp Bool) (same : left =ᵈ right) :
    ENNReal.ofReal (discreteDistance left right) ≤ Pr{let bit ← audit target}[bit = true] := by
  have coupled : RelTriple left right (fun a b => (a = b ∧ (False ↔ False)) ∨ (False ∧ False)) :=
    relTriple_of_evalDistEq same (fun _ => Or.inl ⟨rfl, Iff.rfl⟩)
  have bounded := distance_of_until_bad left right id id (fun _ => False) (fun _ => False) coupled
  rw [audit_probability_zero]
  simpa only [id_map, prEvent_false] using bounded

section Endpoints
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Internal observation rule: exact accepted known/hidden source equality composes with the locally proved observed-handle relation. The required final LR/APP exports discharge this relation internally. -/
theorem known_hidden_observer_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity)
    (handles : (Value × Out) × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n (EA n source KemSK P) (Value × Out) → Bool) (reads : ReadsSlotPresence handles observe)
    (presence : ∀ result ∈ support ((simulateQ (tracedWorld setup codec route)
      (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId (slotOf true) target)).run
        ((fun _ => none), (initialAttempts n).world)),
      ∀ inner, result.1.map (fun finished => finished.2.1) = some inner → ∀ handle, handles inner handle →
        (((ghostSlotPublic result.1).2 handle).isSome ↔ (result.2.1 handle).isSome)) :
    (observe <$> ghostReal setup codec route
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)) =ᵈ
    (observe <$> RegistrationNativeRecordViewCrypto.real setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) configuration bounds first second budget previous
        ensureInit identityIndex serverKeyId target)) := by
  have actual := (ghost_decorated_frame_eq (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target).map (computedGhostObserve observe)
  have computed := by
    simpa only [Functor.map_map, computed_ghost_frame handles observe reads] using actual
  rw [ghost_observer_source setup codec route _ handles observe reads]
  rw [← ghostWorkWith_hidden_real configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route target,
    physical_observer_computed_source setup codec route _ handles observe reads presence]
  exact computed.symm


local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required LR known/hidden observer equality. Actual admitted-test presence behind canonical j is proved internally under the original bounded premise, for every target and winning bit. -/
theorem known_hidden_lr_eq
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
      ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target)) =ᵈ
    (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
      RegistrationNativeRecordViewCrypto.real setup codecD routeD
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
          (pure true) identityIndex serverKeyId target)) := by
  apply known_hidden_observer_eq configuration bounds first second budget previous (pure true) identityIndex serverKeyId codecD routeD target _ _
    (lr_reads_slots setup.source.crypto canonical serverKeyId budget filter guess target winning)
  intro result supported inner found handle observed
  cases outcome : result.1 with
  | none => simp only [outcome, Option.map_none, reduceCtorEq] at found
  | some finished =>
    simp only [outcome, Option.map_some, Option.some.injEq] at found
    subst inner
    rcases observed with ⟨eligible, before, entry, after, left, right, split, query, admitted⟩
    have both := hidden_lr_trace_presence configuration bounds first second budget previous identityIndex serverKeyId bounded filter target
      result supported finished outcome eligible before entry after handle left right split query admitted
    simp only [ghostSlotPublic]
    exact ⟨fun _ => both.2, fun _ => both.1⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required APP known/hidden appView equality. The selector's claimed fresh-entry presence is supplied internally, with original fixed plumbing and every winning bit. -/
theorem known_hidden_app_eq
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
      ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target)) =ᵈ
    (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
      RegistrationNativeRecordViewCrypto.real setup codecD routeD
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
          (pure true) identityIndex serverKeyId target)) := by
  apply known_hidden_observer_eq configuration bounds first second budget previous (pure true) identityIndex serverKeyId codecD routeD target _ _
    (app_reads_slots setup serverKeyId budget claim target winning)
  intro result supported inner found handle observed
  cases outcome : result.1 with
  | none => simp only [outcome, Option.map_none, reduceCtorEq] at found
  | some finished =>
    simp only [outcome, Option.map_some, Option.some.injEq] at found
    subst inner
    rcases observed with ⟨selected, index, guess, entry, claimed, fresh, sameHandle⟩
    subst handle
    have both := hidden_app_trace_presence configuration bounds first second budget previous identityIndex serverKeyId bounded claim target
      result supported finished outcome selected index guess entry claimed fresh
    simp only [ghostSlotPublic]
    exact ⟨fun _ => both.2, fun _ => both.1⟩


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required LR known/hidden until-bad bound with the exact prescribed pure-false audit. -/
theorem known_hidden_until_bad
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ENNReal.ofReal (discreteDistance
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
        ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target))
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codecD routeD
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
            (pure true) identityIndex serverKeyId target))) ≤ Pr{let bit ← audit target}[bit = true] :=
  audit_bound_of_eq target _ _
    (known_hidden_lr_eq configuration bounds first second budget previous identityIndex serverKeyId bounded filter guess target winning)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required APP appView known/hidden until-bad bound with the same observer-independent pure-false audit. -/
theorem app_known_hidden_until_bad
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ENNReal.ofReal (discreteDistance
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
        ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codecD routeD
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
            (pure true) identityIndex serverKeyId target))) ≤ Pr{let bit ← audit target}[bit = true] :=
  audit_bound_of_eq target _ _
    (known_hidden_app_eq configuration bounds first second budget previous identityIndex serverKeyId bounded claim target winning)

end Endpoints
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computedGhostObserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computedGhostObserve

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computedGhostObserve includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostView]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.erase_reads_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.erase_reads_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.erase_reads_slots excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computed_ghost_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computed_ghost_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.computed_ghost_frame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_observer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_observer_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_observer_source includes [BeaconcryptCore.Computational.RegistrationNativeRecordViewCrypto.real_result_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_trace_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_trace_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_trace_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.real_slot_trace]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_computed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_computed_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_computed_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.physical_observer_trace_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_never_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_never_true

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_never_true excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_post_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_post_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_post_free excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_probability_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_probability_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_probability_zero excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_bound_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_bound_of_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_bound_of_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.distance_of_until_bad]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_observer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_observer_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_observer_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_lr_trace_presence]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_app_trace_presence]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_until_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_until_bad

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_until_bad includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_known_hidden_until_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_known_hidden_until_bad

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_known_hidden_until_bad includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq]
