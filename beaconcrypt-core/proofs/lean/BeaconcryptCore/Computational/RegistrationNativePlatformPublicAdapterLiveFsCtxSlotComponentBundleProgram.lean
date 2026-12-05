-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBundleLeaves

/-! Owner-only Bundle syntax carries the original Ed history, hash and writer callbacks without evaluating symbolic private metadata. Exact generic native run equations keep the detached environment structurally while retaining arbitrary underlying state and effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {E KemSK I A : Type} {base : OracleSpec I}

private abbrev OwnerM (n : Nat) (source : RegistrationNativeMldsa.Source) (E KemSK A : Type) :=
  StateT (RegistrationNativeBeaconFrontend.State source)
    (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) A

private def withEnvironment {Owners Environment Value : Type} {m : Type → Type} [Monad m]
    (work : StateT Owners m Value) : StateT Owners (StateT Environment m) Value :=
  fun owners environment => (fun result => (result, environment)) <$> work.run owners

private theorem with_environment_run {Owners Environment Value : Type} {m : Type → Type} [Monad m]
    (work : StateT Owners m Value) (owners : Owners) (environment : Environment) :
    ((withEnvironment work).run owners).run environment =
      (fun result => (result, environment)) <$> work.run owners := rfl

private theorem with_environment_pure {Owners Environment Value : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (value : Value) : withEnvironment (Environment := Environment) (pure value : StateT Owners m Value) = pure value := by
  funext owners environment
  change (fun result => (result, environment)) <$> (pure (value, owners) : m (Value × Owners)) =
    pure ((value, owners), environment)
  exact map_pure _ _

private theorem with_environment_bind {Owners Environment Value Next : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : StateT Owners m Value) (next : Value → StateT Owners m Next) :
    withEnvironment (Environment := Environment) (work >>= next) =
      (withEnvironment work >>= fun value => withEnvironment (next value)) := by
  funext owners environment
  change (fun result => (result, environment)) <$> ((work >>= next).run owners) =
    (((withEnvironment work >>= fun value => withEnvironment (next value)).run owners).run environment)
  simp only [StateT.run_bind, with_environment_run, map_bind, bind_map_left]

private theorem with_environment_hom {Owners Environment : Type} {m : Type → Type} [Monad m] [LawfulMonad m] :
    Cslib.IsMonadHom (StateT Owners m) (StateT Owners (StateT Environment m)) withEnvironment :=
  .mk' with_environment_pure with_environment_bind

/-- Actual outgoing Bundle requests use the same hash, pure signing decision and chronological owner Ed history, with no detached-Env read or write. -/
noncomputable def outgoing (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    QueryImpl RegistrationBeaconInitExecutor.Spec (OwnerM n source E KemSK)
  | .inl (.hash request) => StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
      (.inl (.inl (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))))))
  | .inl (.sign _ _ _) => pure .None
  | .inr request => by
      classical
      exact if request.public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519 then
        do
          let message := TranscriptAuthParts.absSlice request.message
          let signature := setup.joint.sign owner.identitySeed message
          modify fun owners => match owners[index]? with
            | none => owners
            | some current => owners.set index {current with edHistory := current.edHistory ++ [.signed message signature]}
          pure (RegistrationAuthenticationShared.openedBytes (some (signature.toList ++ message)))
      else pure .None

private theorem outgoing_lift {Auxiliary : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    withEnvironment (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (outgoing (n := n) (E := E) setup index owner query) =
      RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.outgoing setup source index owner query) := by
  funext owners environment
  change (fun result => (result, environment)) <$> (outgoing setup index owner query).run owners =
    simulateQ RegistrationNativePlatformGenericBundle.trustedLift
      (((RegistrationNativeBeaconFrontend.outgoing setup source index owner query).run owners).run environment)
  cases query with
  | inl query =>
      cases query with
      | hash request =>
          simp only [outgoing, RegistrationNativeBeaconFrontend.outgoing, RegistrationNativeBeaconFrontend.hash,
            RegistrationNativeBeaconFrontend.effect, StateT.run_map, StateT.run_lift, bind_pure_comp, simulateQ_map,
            simulateQ_spec_query, RegistrationNativePlatformGenericBundle.trustedLift, Functor.map_map]
      | sign request payload digest =>
          simp only [outgoing, RegistrationNativeBeaconFrontend.outgoing, StateT.run_pure, simulateQ_pure, map_pure]
  | inr request =>
      classical
      by_cases admitted : request.public_key = PqxdhRootTableInitialization.rootArray
          (setup.joint.publicKeys owner.identitySeed).ed25519
      · simp only [outgoing, RegistrationNativeBeaconFrontend.outgoing, ite_eq_left admitted,
          RegistrationNativeBeaconFrontend.logEd, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, simulateQ_pure, map_pure]
        rfl
      · simp only [outgoing, RegistrationNativeBeaconFrontend.outgoing, ite_eq_right admitted,
          StateT.run_pure, simulateQ_pure, map_pure]

private theorem environment_simulate {Owners Environment J Value : Type} {m : Type → Type}
    [Monad m] [LawfulMonad m] {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT Owners m)) (work : OracleComp spec Value) :
    withEnvironment (Environment := Environment) (simulateQ implementation work) =
      simulateQ (fun query => withEnvironment (implementation query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, with_environment_pure]
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, with_environment_bind, ih]

private theorem effect_lift {Auxiliary : Type} (query : (EnvEffects n).Domain) :
    withEnvironment (Owners := RegistrationNativeBeaconFrontend.State source)
      (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
        ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl query)))) =
      RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.effect query) := by
  funext owners environment
  change (fun result => (result, environment)) <$>
    (StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
        ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl query)))).run owners =
      simulateQ RegistrationNativePlatformGenericBundle.trustedLift
        (((RegistrationNativeBeaconFrontend.effect query).run owners).run environment)
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run_map, StateT.run_lift,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.trustedLift,
    Functor.map_map]
  rfl

private noncomputable def sample (work : ProbComp A) : OwnerM n source E KemSK A :=
  simulateQ (fun query => StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
    (.inl (.inl (.inl query))))) work

private theorem sample_lift {Auxiliary : Type} (work : ProbComp A) :
    withEnvironment (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (sample (n := n) (source := source) (E := E) (KemSK := KemSK) work) =
      RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.sample work) := by
  rw [sample, environment_simulate, RegistrationNativeBeaconFrontend.sample,
    RegistrationNativePlatformGenericBundle.liftLegacy_simulate]
  apply congrArg (fun implementation => simulateQ implementation work)
  funext query
  exact effect_lift (.inl query)

/-- The literal extracted Init writer runs once in the owner-only language, retaining every result and all underlying platform effects. -/
def encoder (view : registration.InitView) : OwnerM n source E KemSK
    (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  StateT.lift (simulateQ RegistrationNativePlatformGenericBundle.writerLift
    (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeInit
      (E := E) (m := BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.initPacket view)).run)

private theorem encoder_lift {Auxiliary : Type} (view : registration.InitView) :
    withEnvironment (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (encoder (n := n) (source := source) (E := E) (KemSK := KemSK) view) =
      RegistrationNativePlatformGenericBundle.encoder E view := by
  funext owners environment
  change (fun result => (result, environment)) <$> (encoder view).run owners =
    (((RegistrationNativePlatformGenericBundle.encoder E view).run owners).run environment)
  simp only [encoder, RegistrationNativePlatformGenericBundle.encoder,
    RegistrationNativePlatformGenericBundle.encoderWith, StateT.run_map, StateT.run_lift,
    bind_pure_comp, Functor.map_map]

private theorem environment_get {Owners Environment : Type} {m : Type → Type} [Monad m] [LawfulMonad m] :
    withEnvironment (Environment := Environment) (get : StateT Owners m Owners) = get := by
  funext owners environment
  change (fun result => (result, environment)) <$> (pure (owners, owners) : m (Owners × Owners)) =
    pure ((owners, owners), environment)
  exact map_pure _ _

private def phase (index : Nat) (next : RegistrationNativeBeaconFrontend.Phase) : OwnerM n source E KemSK Unit :=
  modify fun owners => match owners[index]? with
    | none => owners
    | some current => owners.set index {current with phase := next}

private theorem phase_lift {Auxiliary : Type} (index : Nat) (next : RegistrationNativeBeaconFrontend.Phase) :
    withEnvironment (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (phase (n := n) (source := source) (E := E) (KemSK := KemSK) index next) =
      RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.updatePhase index next) := by
  funext owners environment
  change (fun result => (result, environment)) <$> (phase index next).run owners =
    simulateQ RegistrationNativePlatformGenericBundle.trustedLift
      (((RegistrationNativeBeaconFrontend.updatePhase index next).run owners).run environment)
  simp only [phase, RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, map_pure]
  rfl

/-- The exact original Bundle controller keeps owner lookup, optional original scalar sample, publication, every writer/Rust outcome and successful phase/physical-owner advancement in its original order. -/
noncomputable def program (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    OwnerM n source E KemSK (RustM (Option (alloc.vec.Vec U8))) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.ok none)
  | some owner =>
    let selected : Option (Option PqxdhJointGapDh.ScalarBytes) := match owner.phase with
      | .fresh => some none
      | .freshWithCoins scalar => some (some scalar)
      | _ => none
    match selected with
    | none => pure (.ok none)
    | some supplied => do
      let oneTime ← match supplied with
        | some scalar => pure scalar
        | none => sample PqxdhJointGapDh.sampleScalar
      let published ← RegistrationNativePlatformBeaconPublication.begin (outgoing setup index owner) encoder
        ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
      match published with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok finished) => do
        phase index (.initSent finished.pending oneTime)
        let _ ← StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
          (.inl (.inl (.inr (.advanceOwner owner.worldOwner .initSent)))))
        pure (.ok (some finished.encoded))

private theorem program_lift {Auxiliary : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    withEnvironment (Environment := RegistrationWorldAgreementCompiler.EnvState Auxiliary)
      (program (n := n) (source := source) (E := E) setup index) =
      RegistrationNativePlatformGenericBundle.program E setup source index := by
  unfold program RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  rw [with_environment_bind, environment_get]
  apply bind_congr
  intro owners
  cases owned : owners[index]? with
  | none => exact with_environment_pure _
  | some owner =>
      dsimp only
      cases owner.phase <;> simp only [with_environment_pure]
      all_goals
        rw [with_environment_bind]
        simp only [sample_lift, with_environment_pure]
        apply bind_congr
        intro oneTime
        rw [with_environment_bind, RegistrationNativePlatformBeaconMap.begin with_environment_hom]
        simp_rw [outgoing_lift, encoder_lift]
        apply bind_congr
        intro published
        cases published with
        | fail error => exact with_environment_pure _
        | div => exact with_environment_pure _
        | ok result =>
            cases result with
            | Err previous => exact with_environment_pure _
            | Ok finished =>
                simp only [with_environment_bind, phase_lift, effect_lift, with_environment_pure]
                rfl

/-- The complete original native Bundle run equals the owner-only program with the same supplied detached native Env, for any lawful effectful underlying interpreter; no backend state is erased. -/
theorem program_run {Auxiliary : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformGenericBundle.evaluate implementation
      (RegistrationNativePlatformGenericBundle.program E setup source index)).run owners).run environment =
      (fun result => (result, environment)) <$>
        simulateQ implementation ((program setup index).run owners) := by
  change simulateQ implementation
    (((RegistrationNativePlatformGenericBundle.program E setup source index).run owners).run environment) = _
  rw [← program_lift]
  change simulateQ implementation ((fun result => (result, environment)) <$> (program setup index).run owners) = _
  rw [simulateQ_map]

/-- Actual owner-only Bundle syntax internally inherits the original all-branch World/writer scope, without any caller environment, syntax or whole-method certificate. -/
theorem program_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    AllQueriesSatisfy ((program (n := n) (E := E) setup index).run owners)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (n := n) (E := E) (KemSK := KemSK)) := by
  let environment : RegistrationWorldAgreementCompiler.EnvState Unit := ⟨(), [], [], []⟩
  have certificate := RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe
    (n := n) (E := E) (Auxiliary := Unit) setup index owners environment
  rw [← program_lift] at certificate
  change AllQueriesSatisfy ((fun result => (result, environment)) <$> (program setup index).run owners) _ at certificate
  exact (isQueryBound_map_iff _ _ () _ _).mp certificate

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.outgoing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.encoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.encoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.outgoing includes [
  BeaconcryptCore.Refinement.RegistrationInputs.hashBytes,
  BeaconcryptCore.Computational.PqxdhJointIdentity.Event.signed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.outgoing excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.encoder includes [
  BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeInit,
  BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle.writerLift]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.outgoing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.encoder,
  BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication.begin,
  BeaconcryptCore.Computational.PqxdhJointGapDh.sampleScalar]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformBeaconMap.begin,
  BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle.liftLegacy_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe,
  OracleComp.isQueryBound_map_iff]
