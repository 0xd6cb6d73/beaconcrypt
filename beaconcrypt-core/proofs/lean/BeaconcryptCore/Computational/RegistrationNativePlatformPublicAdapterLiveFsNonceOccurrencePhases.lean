-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceTokens
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconPrepareFinish
import BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend

/-! The actual Slot Finish phase transition and its original pre-transition refusal branches. Full owner, environment, observations and Word state remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- The actual phase callback updates only the present owner's phase and keeps all lower state. -/
theorem phaseBase_full (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    Component.BeaconFinish.phaseBase index phase owners environment before =
      pure ((((), match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase}), environment), before) := rfl

/-- After the actual transition, the selected owner has exactly the supplied phase. -/
theorem phaseBase_at (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some owner)
    (result : ((Unit × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.phaseBase index phase owners environment before)) :
    result.1.1.2[index]? = some {owner with phase} ∧
      result.1.2 = environment ∧ result.2 = before := by
  rw [phaseBase_full, found] at supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  have bound : index < owners.length := List.getElem?_eq_some_iff.mp found |>.1
  simp [bound]

/-- A missing original owner ends before phase or authentication effects. -/
theorem prepare_absent (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (absent : owners[index]? = none) :
    Component.BeaconFinish.prepare setup index packet owners environment before =
      pure (((Prepared.finished (.ok none), owners), environment), before) := by
  change (((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before = _
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind,
    absent, StateT.run_pure]

/-- A present owner outside InitSent ends without entering any Finish callback. -/
theorem prepare_inactive (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some owner)
    (inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime) :
    Component.BeaconFinish.prepare setup index packet owners environment before =
      pure (((Prepared.finished (.ok none), owners), environment), before) := by
  change (((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before = _
  cases phase : owner.phase <;> first
  | exact (inactive _ _ phase).elim
  | simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind,
      found, phase, StateT.run_pure]

/-- Failure to obtain aborted-state data is genuinely before the phase transition. -/
theorem prepare_aborted_fail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some owner)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (phase : owner.phase = .initSent pending oneTime) (error : Error)
    (failed : pending.aborted_state = .fail error) :
    Component.BeaconFinish.prepare setup index packet owners environment before =
      pure (((Prepared.finished (.fail error), owners), environment), before) := by
  change (((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before = _
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind,
    found, phase, failed, StateT.run_pure]

/-- Divergence while obtaining aborted-state data also precedes all callbacks. -/
theorem prepare_aborted_div (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some owner)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (phase : owner.phase = .initSent pending oneTime) (diverged : pending.aborted_state = .div) :
    Component.BeaconFinish.prepare setup index packet owners environment before =
      pure (((Prepared.finished .div, owners), environment), before) := by
  change (((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before = _
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind,
    found, phase, diverged, StateT.run_pure]

private theorem simulate_lift_run {ι S A : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (work : OracleComp spec A) (state : S) :
    (simulateQ (fun query => StateT.lift (impl query)) work).run state =
      (fun value => (value, state)) <$> simulateQ impl work := by
  induction work using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind query rest ih =>
    simp [simulateQ_bind, StateT.run_bind, StateT.run_lift,
      ih, map_eq_pure_bind, bind_assoc, -bind_pure_comp]

private noncomputable def authenticationLower
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (StateT Env
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec))) :=
  fun query => Prod.fst <$> (Component.BeaconFinish.authentication setup query).run []

private theorem authentication_lift
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    Component.BeaconFinish.authentication (n := n) (source := source) (P := P) setup query =
      StateT.lift (authenticationLower setup query) := by
  funext owners environment before
  change (((Component.BeaconFinish.authentication setup query).run owners).run environment).run before =
    (((StateT.lift (authenticationLower setup query)).run owners).run environment).run before
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    authenticationLower, StateT.run_map]
  cases query with
  | hash request =>
    simp [Component.BeaconFinish.authentication, StateT.run,
      map_eq_pure_bind, bind_assoc, -bind_pure_comp]
  | mldsa request => rfl
  | ed25519 request => rfl

/-- Actual response authentication leaves the complete entering owner list unchanged. -/
private theorem authentication_owner_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    {A : Type} (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    (simulateQ (Component.BeaconFinish.authentication (n := n) (source := source) (P := P) setup) work).run owners =
      (fun value => (value, owners)) <$> simulateQ (authenticationLower setup) work := by
  have equal : Component.BeaconFinish.authentication (n := n) (source := source) (P := P) setup =
      fun query => StateT.lift (authenticationLower setup query) := by
    funext query
    exact authentication_lift setup query
  rw [equal]
  exact simulate_lift_run _ _ _

/-- Every actual supported authentication result retains its entering owner list. -/
theorem authentication_owners (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    {A : Type} (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((((simulateQ (Component.BeaconFinish.authentication setup) work).run owners).run environment).run before)) :
    result.1.1.2 = owners := by
  rw [authentication_owner_frame] at supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

/-- The normal preparation prefix consumes InitSent before authenticating, retaining reached lower state. -/
theorem prepareAuthentication_owners (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet owners environment before)) :
    result.1.1.2 = (match owners[index]? with
      | none => owners
      | some owner => owners.set index {owner with phase := .aborted aborted}) := by
  have phaseRun :
      (Component.BeaconFinish.phaseBase (n := n) (source := source) (P := P) (KemSK := KemSK)
        index (.aborted aborted)).run owners =
      pure ((), match owners[index]? with
        | none => owners
        | some owner => owners.set index {owner with phase := .aborted aborted}) := rfl
  change result ∈ support
    ((((Component.BeaconFinish.prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareAuthentication, StateT.run_bind, phaseRun, pure_bind] at supported
  exact authentication_owners setup _ _ _ _ _ supported

/-- Every actual preparation choice keeps the current owner state, except a pre-verification rejection: it returns `.finished (.ok none)` and writes the saved phase back at `index` (upstream c5ed42a8). -/
theorem prepareChoice_owners {index : Nat}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.prepareChoice index owner oneTime reply owners environment before)) :
    result.1.1.2 = owners ∨ (result.1.1.1 = .finished (.ok none) ∧ result.1.1.2 = (match owners[index]? with
      | none => owners
      | some current => owners.set index {current with phase := owner.phase})) := by
  change result ∈ support
    ((((Component.BeaconFinish.prepareChoice index owner oneTime reply).run owners).run environment).run before) at supported
  cases reply with
  | fail error =>
    left
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
    obtain ⟨raw, _, rfl⟩ := called
    rfl
  | div =>
    left
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
    obtain ⟨raw, _, rfl⟩ := called
    rfl
  | ok reply =>
    cases reply with
    | Ok authenticated =>
      left
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | Err failure =>
      cases failure with
      | Rejected _ =>
        right
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, called, rfl⟩ := supported
        rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at called
        subst actual
        exact ⟨rfl, rfl⟩
      | Aborted _ =>
        left
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, called, rfl⟩ := supported
        simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
        obtain ⟨raw, _, rfl⟩ := called
        rfl

/-- Writing a phase over the aborted owner at the same index is the same as writing it over the entering owner. -/
private theorem restore_after_abort (index : Nat) (aborted : pqxdh.BeaconAborted)
    (phase : RegistrationNativeBeaconFrontend.Phase) (owners : RegistrationNativeBeaconFrontend.State source) :
    (match (match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .aborted aborted})[index]? with
      | none => (match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .aborted aborted})
      | some current => (match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .aborted aborted}).set index {current with phase := phase}) =
    (match owners[index]? with
      | none => owners
      | some current => owners.set index {current with phase := phase}) := by
  cases found : owners[index]? with
  | none =>
    show (match owners[index]? with
      | none => owners
      | some reread => owners.set index {reread with phase := phase}) = owners
    rw [found]
  | some current =>
    have inside : index < owners.length := (List.getElem?_eq_some_iff.mp found).1
    show (match (owners.set index {current with phase := .aborted aborted})[index]? with
      | none => owners.set index {current with phase := .aborted aborted}
      | some reread => (owners.set index {current with phase := .aborted aborted}).set index {reread with phase := phase}) =
        owners.set index {current with phase := phase}
    rw [List.getElem?_set_self inside]
    exact List.set_set ..

/-- Actual active preparation returns the consumed owner state after every authentication outcome, except a pre-verification rejection, which returns `.finished (.ok none)` and leaves the saved phase written back at `index`. -/
theorem prepareActive_owners (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet owners environment before)) :
    result.1.1.2 = (match owners[index]? with
      | none => owners
      | some current => owners.set index {current with phase := .aborted aborted}) ∨
    (result.1.1.1 = .finished (.ok none) ∧ result.1.1.2 = (match owners[index]? with
      | none => owners
      | some current => owners.set index {current with phase := owner.phase})) := by
  change result ∈ support
    ((((Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨authenticated, authSupported, supported⟩ := supported
  have afterAuthentication := prepareAuthentication_owners setup index pending aborted packet
    owners environment before authenticated authSupported
  rcases prepareChoice_owners owner oneTime authenticated.1.1.1 authenticated.1.1.2
    authenticated.1.2 authenticated.2 result supported with kept | ⟨rejected, restored⟩
  · exact Or.inl (kept.trans afterAuthentication)
  · refine Or.inr ⟨rejected, ?_⟩
    rw [restored, afterAuthentication]
    exact restore_after_abort index aborted owner.phase owners

/-- On the normal active branch the stored owner is aborted, regardless of its reply, unless a pre-verification rejection returned `.finished (.ok none)` and restored the entering owner. -/
theorem prepareActive_at (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (found : owners[index]? = some owner)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet owners environment before)) :
    result.1.1.2[index]? = some {owner with phase := .aborted aborted} ∨
      (result.1.1.1 = .finished (.ok none) ∧ result.1.1.2[index]? = some owner) := by
  have bound : index < owners.length := List.getElem?_eq_some_iff.mp found |>.1
  rcases prepareActive_owners setup index owner oneTime pending aborted packet owners environment before result supported
    with kept | ⟨rejected, restored⟩
  · left
    rw [kept, found]
    simp [bound]
  · right
    refine ⟨rejected, ?_⟩
    rw [restored, found]
    show (owners.set index {owner with phase := owner.phase})[index]? = some owner
    rw [List.getElem?_set_self bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_aborted_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_aborted_fail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_aborted_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_aborted_div

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareAuthentication_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareAuthentication_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareChoice_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareChoice_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_at

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_full]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareAuthentication_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareAuthentication_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareChoice_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners]
