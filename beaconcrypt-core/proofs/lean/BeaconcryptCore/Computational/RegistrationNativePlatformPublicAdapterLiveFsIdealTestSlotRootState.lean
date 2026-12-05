-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening

/-! Actual root callbacks associate the returned handle, native reference entry and ordered observation from one execution. They preserve all installed kernels while changing only the original root memo and saved receipt fields; original admission and optional-reply branches remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (KernelNext)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem leaf_fixed (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (reached : result ∈ support ((rootLeaf hmac index request word).run before))
    (handle : CellService.Handle) (present : result.1 = some handle) :
    RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · exact admitted.2
  · simp only [rootLeaf, StateT.run, admitted, ite_false, pure_bind, support_pure, Set.mem_singleton_iff] at reached
    subst result
    cases present

/-- One actual root leaf preserves every installed kernel and stores the same successful handle under its actual reference key. -/
theorem leaf_fields (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (reached : result ∈ support ((rootLeaf hmac index request word).run before)) :
    ExistingKernels result.2.1.1 before.1.1 ∧
      ∀ handle, result.1 = some handle → RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request ∧
        result.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) = handle := by
  have fixed := leaf_fixed hmac index request word before result reached
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
        simp only [rootLeaf, StateT.run, admitted, ite_true, pure_bind, support_pure, Set.mem_singleton_iff] at reached
        subst result
        constructor
        · intro owner old present
          refine ⟨old, ?_, fun _ aligned => aligned⟩
          cases owner <;> exact present
        · intro handle present
          cases Option.some.inj present
          refine ⟨fixed _ rfl, ?_⟩
          simp
    | atom =>
        simp only [rootLeaf, StateT.run, admitted, ite_true, bind_pure_comp, Functor.map_map, support_map] at reached
        obtain ⟨actual, _called, rfl⟩ := reached
        constructor
        · intro owner old present
          refine ⟨old, ?_, fun _ aligned => aligned⟩
          cases owner <;> exact present
        · intro handle present
          cases Option.some.inj present
          refine ⟨fixed _ rfl, ?_⟩
          simp
  · simp only [rootLeaf, StateT.run, admitted, ite_false, pure_bind, support_pure, Set.mem_singleton_iff] at reached
    subst result
    constructor
    · intro owner old present
      exact ⟨old, present, fun _ aligned => aligned⟩
    · intro handle present
      cases present

/-- Actual successful root programs append exactly the handle stored at their own reference key, while retaining every old kernel. -/
theorem program_fields (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((rootProgram hmac index query).run before)) :
    ExistingKernels result.2.2.1.1 before.2.1.1 ∧
      (result.1 = true → ∃ handle, result.2.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2) = handle ∧
        result.2.1 = before.1 ++ [some handle]) := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  have fields := leaf_fields hmac index _ query.2 before.2 actual called
  refine ⟨fields.1, ?_⟩
  intro successful
  cases selected : actual.1 with
  | none => simp only [selected, Option.isSome_none, Bool.false_eq_true] at successful
  | some handle =>
      have stored := fields.2 handle selected
      refine ⟨handle, stored.2, ?_⟩
      simp only [stored.1, ite_true]

/-- The final observed successful handle is the same one currently stored under that actual root reference. -/
theorem program_last (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((rootProgram hmac index query).run before)) (successful : result.1 = true) :
    ∃ handle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.2.1 = some handle ∧
      result.2.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2) = handle := by
  obtain ⟨handle, stored, observed⟩ := (program_fields hmac index query before result reached).2 successful
  refine ⟨handle, ?_, stored⟩
  rw [observed]
  simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last, List.foldl_append]


/-- A returned reference is associated with the same last observed handle in its actual reached Word. -/
def ReferenceObserved (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (after : List (Option CellService.Handle) × State n source P KemSK) : Prop :=
  ∃ handle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last after.1 = some handle ∧
    after.2.1.1.roots ready.reference = handle

/-- The actual root-reference program returns its pre-clear request key with the exact successful observation/store pair. -/
theorem program_reference (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((simulateQ (rootProgram hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before),
      ∀ ready, result.1 = .beacon ready → ReferenceObserved ready result.2 := by
  intro result reached ready returned
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  cases present : actual.1 with
  | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, present, Bool.false_eq_true, ite_false] at returned
      cases candidate : pending.candidate <;> simp only [candidate] at returned <;> cases returned
  | true =>
      have fields := program_last hmac index (pending, word) before actual called present
      cases candidate : pending.candidate with
      | Server original binding =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, present, ite_true, candidate] at returned
          cases returned
      | Beacon original binding ciphertext =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, present, ite_true, candidate] at returned
          cases RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion.beacon.inj returned
          exact fields


/-- Exact flattened driver state retains both detached metadata layers, observations and the complete native Word. -/
abbrev DriverState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  (RegistrationNativeBeaconFrontend.State source × Env) × (List (Option CellService.Handle) × State n source P KemSK)

/-- The actual root handler is only reassociated through the original two detached local layers. -/
noncomputable def rootFlat (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (DriverState n source P KemSK) (OracleComp ServiceSpec)) :=
  QueryImpl.flattenStateT (QueryImpl.flattenStateT
    ((Component.BeaconFinish.beaconRoot (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index) :
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
        (Component.InitialOpening.BeaconM n source P KemSK)))

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  exact StateT.run_map f work before

/-- Flattening keeps the same actual root reply and reached lower state, leaving both detached local layers untouched. -/
theorem root_flat_run (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : DriverState n source P KemSK) :
    ((rootFlat hmac index query).run before) =
      (fun actual => (actual.1, (before.1, actual.2))) <$> ((rootProgram hmac index query).run before.2) := by
  simp only [rootFlat, QueryImpl.flattenStateT, StateT.run, StateT.mk, Component.BeaconFinish.beaconRoot,
    Component.BeaconFinish.beaconBase, map_apply, Functor.map_map]

private theorem flat_program_reference (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word) (before : DriverState n source P KemSK) :
    ∀ result ∈ support ((simulateQ (rootFlat hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before),
      ∀ ready, result.1 = .beacon ready → ReferenceObserved ready result.2.2 := by
  intro result reached ready returned
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, root_flat_run, Functor.map_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  apply program_reference hmac index pending word before.2
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word actual.1, actual.2) ?_ ready returned
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map]
  exact ⟨actual, called, rfl⟩


open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Frame Old Outcome)

private theorem lifted_root {A : Type} (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (old : QueryImpl Old (StateT (DriverState n source P KemSK) (OracleComp ServiceSpec)))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec A) :
    simulateQ (rootFlat (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index + old)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift work) =
        simulateQ (rootFlat hmac index) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  change simulateQ (rootFlat (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index + old)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.query (.inl query)) = rootFlat hmac index query
  simp only [simulateQ_spec_query]
  rfl

/-- The original bounded driver obtains every successful Beacon reference from its terminal actual root callback; arbitrary earlier ordinary callbacks require no source certificate. -/
theorem drive_reference (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (old : QueryImpl Old (StateT (DriverState n source P KemSK) (OracleComp ServiceSpec)))
    (fuel : Nat) (frame : Frame) (before : DriverState n source P KemSK) :
    ∀ result ∈ support ((simulateQ (rootFlat (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index + old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before),
      ∀ word ready, result.1 = ok (.completed word (.beacon ready)) → ReferenceObserved ready result.2.2 := by
  induction fuel generalizing frame before with
  | zero =>
      intro result reached word ready returned
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | succ fuel ih =>
      intro result reached word ready returned
      cases phase : frame.skeleton
      case RootKdf pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_map, StateT.run_map, lifted_root, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        have completion := (Outcome.completed.inj (RustM.ok.inj returned)).2
        exact flat_program_reference hmac index
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word before actual called ready completion
      all_goals
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at reached
        obtain ⟨actual, _called, continued⟩ := reached
        cases decision : actual.1 with
        | ok next =>
            simp only [decision] at continued
            exact ih next actual.2 result continued word ready returned
        | fail error =>
            simp only [decision, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
            subst result
            cases returned
        | div =>
            simp only [decision, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
            subst result
            cases returned


private theorem nested_run {A : Type}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (Component.InitialOpening.BeaconM n source P KemSK))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (QueryImpl.flattenStateT (QueryImpl.flattenStateT implementation)) work).run ((owners, environment), before)) =
      (fun actual => (actual.1.1.1, ((actual.1.1.2, actual.1.2), actual.2))) <$>
        ((((simulateQ implementation work).run owners).run environment).run before) := by
  simp only [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, StateT.run_map, Functor.map_map]

/-- The original nested driver retains the same successful reference association together with both reached metadata layers and the whole lower Word. -/
theorem nested_drive_reference (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (old : QueryImpl Old (Component.InitialOpening.BeaconM n source P KemSK))
    (fuel : Nat) (frame : Frame) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    let rootHandler : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (Component.InitialOpening.BeaconM n source P KemSK) := Component.BeaconFinish.beaconRoot hmac index
    ∀ result ∈ support ((((simulateQ (rootHandler + old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run owners).run environment).run before),
      ∀ word ready, result.1.1.1 = ok (.completed word (.beacon ready)) → ReferenceObserved ready result.2 := by
  intro rootHandler result reached word ready returned
  let flatOld : QueryImpl Old (StateT (DriverState n source P KemSK) (OracleComp ServiceSpec)) :=
    QueryImpl.flattenStateT (QueryImpl.flattenStateT old)
  have handlers : QueryImpl.flattenStateT (QueryImpl.flattenStateT
      (QueryImpl.add (m := Component.InitialOpening.BeaconM n source P KemSK) rootHandler old)) =
      QueryImpl.add (spec₁ := RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec) (spec₂ := Old)
        (m := StateT (DriverState n source P KemSK) (OracleComp ServiceSpec))
        (rootFlat (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index) flatOld := by
    funext query
    cases query <;> rfl
  have actual : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (QueryImpl.add (m := StateT (DriverState n source P KemSK) (OracleComp ServiceSpec))
        (rootFlat (n := n) (source := source) (P := P) (KemSK := KemSK) hmac index) flatOld)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run ((owners, environment), before)) := by
    rw [← handlers, nested_run, support_map]
    exact ⟨result, reached, rfl⟩
  exact drive_reference hmac index flatOld fuel frame ((owners, environment), before) _ actual word ready returned


private theorem completion_origin (result : RustM Outcome)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (returned : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result = ok (some ready)) :
    ∃ word, result = ok (.completed word (.beacon ready)) := by
  cases result with
  | fail error => cases returned
  | div => cases returned
  | ok value =>
      cases value with
      | native frame => cases returned
      | completed word completion =>
          cases completion with
          | rejected aborted => cases returned
          | server current => cases returned
          | beacon current =>
              have same := Option.some.inj (RustM.ok.inj returned)
              subst current
              exact ⟨word, rfl⟩

/-- Original admission and every unfinished/failed driver branch retain the exact successful reference association without a successful-admission premise. -/
theorem admission_reference (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (old : QueryImpl Old (Component.InitialOpening.BeaconM n source P KemSK))
    (fuel : Nat) (entered : RustM agreement.AgreementEffect) (inputWord : RegistrationNativeSecretWord.Word)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    let rootHandler : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (Component.InitialOpening.BeaconM n source P KemSK) := Component.BeaconFinish.beaconRoot hmac index
    ∀ result ∈ support ((((simulateQ (rootHandler + old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entered inputWord)).run owners).run environment).run before),
      ∀ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1.1.1 = ok (some ready) →
        ReferenceObserved ready result.2 := by
  intro rootHandler result reached ready returned
  cases entered with
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | ok phase =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission] at reached
      obtain ⟨word, completed⟩ := completion_origin _ ready returned
      exact nested_drive_reference hmac index old fuel ⟨phase, inputWord⟩ owners environment before
        result reached word ready completed


open PqxdhKemIndCca
variable {I : Type} {base : OracleSpec I}

/-- The actual Beacon agreement supplies the exact current reference/last-observation identity internally, across every original admission and bounded-driver branch. -/
theorem agreement_reference (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed owner oneTime
      rootIndex authenticated).run owners).run environment).run before),
      ∀ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1.1.1 = ok (some ready) →
        ReferenceObserved ready result.2 := by
  intro result reached ready returned
  have handler : Component.BeaconFinish.beaconDriver (n := n) (source := source) (P := P)
      setup selected pairs publicKey challenge exposed owner oneTime rootIndex =
      QueryImpl.add (m := Component.InitialOpening.BeaconM n source P KemSK)
        (Component.BeaconFinish.beaconRoot setup.hmac rootIndex :
          QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
            (Component.InitialOpening.BeaconM n source P KemSK))
        (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime :
          QueryImpl Old (Component.InitialOpening.BeaconM n source P KemSK)) := by
    funext query
    cases query <;> rfl
  simp only [Component.BeaconFinish.agreement, RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon] at reached
  rw [handler] at reached
  exact admission_reference setup.hmac rootIndex
    (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime :
      QueryImpl Old (Component.InitialOpening.BeaconM n source P KemSK))
    9 (agreement.begin_beacon_agreement authenticated) RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
    owners environment before result reached ready returned


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.leaf_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.leaf_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_last

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.ReferenceObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.ReferenceObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.DriverState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.DriverState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.rootFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.rootFlat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.root_flat_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.root_flat_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.drive_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.drive_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.nested_drive_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.nested_drive_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.admission_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.admission_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.agreement_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.agreement_reference

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.leaf_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_last includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.program_last]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.rootFlat includes [
  QueryImpl.flattenStateT,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.nested_drive_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.drive_reference]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.admission_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.nested_drive_reference]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.agreement_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.admission_reference]
