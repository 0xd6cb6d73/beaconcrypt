-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishFrames

/-! Finish preparation changes the selected phase before authentication. The actual successful prepared result retains its saved physical address at the same reached owner index, without assuming that the complete saved owner or environment remains unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual local update retains all fields except the chosen phase. -/
def finishPhaseOwners (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) : RegistrationNativeBeaconFrontend.State source :=
  match owners[index]? with
  | none => owners
  | some current => owners.set index {current with phase}

/-- At the present index the phase update retains the same physical address. -/
theorem finish_phase_address (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (saved : RegistrationNativeBeaconFrontend.Owner source)
    (found : owners[index]? = some saved) :
    ∃ current, (finishPhaseOwners index phase owners)[index]? = some current ∧ current.worldOwner = saved.worldOwner := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨{saved with phase}, ?_, rfl⟩
  simp only [finishPhaseOwners, found]
  simp only [List.getElem?_set_self, bound]

/-- Literal preparation first updates the phase and then runs the actual authentication program. -/
theorem finish_authentication_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) =
      ((((simulateQ (authentication setup)
        (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))).run
          (finishPhaseOwners index (.aborted aborted) owners)).run environment).run before) := rfl

/-- The actual supported authentication result retains precisely the updated local owner list. -/
theorem finish_authentication_owners {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RustM RegistrationResponseExecutor.ResponseResult) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before)) :
    result.1.1.2 = finishPhaseOwners index (.aborted aborted) owners := by
  rw [finish_authentication_run] at supported
  exact authentication_program_owners setup _ _ environment before result supported

/-- A negative choice cannot become an authenticated result; the positive choice retains the actual saved owner and current owner list. -/
theorem finish_choice_authenticated {index : Nat}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((((prepareChoice index owner oneTime reply).run owners).run environment).run before))
    (selected : result.1.1.1 = .authenticated saved scalar authenticated) :
    result.1.1.2 = owners ∧ saved = owner := by
  cases reply with
  | fail error =>
      simp only [prepareChoice, StateT.run_map] at supported
      obtain ⟨actual, _, equal⟩ := OracleComp.mem_support_map_peel _ _ supported
      subst result
      cases selected
  | div =>
      simp only [prepareChoice, StateT.run_map] at supported
      obtain ⟨actual, _, equal⟩ := OracleComp.mem_support_map_peel _ _ supported
      subst result
      cases selected
  | ok value =>
      cases value with
      | Err error =>
          cases error <;>
          · simp only [prepareChoice, StateT.run_map] at supported
            obtain ⟨actual, _, equal⟩ := OracleComp.mem_support_map_peel _ _ supported
            subst result
            cases selected
      | Ok accepted =>
          change result ∈ support (pure (((Prepared.authenticated owner oneTime accepted, owners), environment), before) : OracleComp ServiceSpec _) at supported
          have same : result = (((Prepared.authenticated owner oneTime accepted, owners), environment), before) := by simpa using supported
          cases same
          cases selected
          exact ⟨rfl, rfl⟩

/-- The active authentication/choice bind keeps the saved physical address at the actual current index. -/
theorem finish_active_address {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (found : owners[index]? = some owner)
    (supported : result ∈ support ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before))
    (selected : result.1.1.1 = .authenticated saved scalar authenticated) :
    ∃ current, result.1.1.2[index]? = some current ∧ current.worldOwner = saved.worldOwner := by
  rw [prepareActive, beacon_bind_run] at supported
  obtain ⟨head, headSupported, tailSupported⟩ := OracleComp.mem_support_bind_peel _ _ supported
  obtain ⟨sameOwners, sameSaved⟩ := finish_choice_authenticated owner oneTime head.1.1.1
    head.1.1.2 head.1.2 head.2 result saved scalar authenticated tailSupported selected
  subst saved
  have headOwners := finish_authentication_owners setup index pending aborted packet owners environment before head headSupported
  rw [sameOwners, headOwners]
  exact finish_phase_address index (.aborted aborted) owners owner found

/-- Literal whole preparation selects the supplied owner internally and retains every original missing/phase/Rust branch. -/
theorem finish_prepare_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((prepare setup index packet).run owners).run environment).run before) =
      (match owners[index]? with
      | none => pure (((Prepared.finished (.ok none), owners), environment), before)
      | some owner => match owner.phase with
        | .initSent pending oneTime => match pending.aborted_state with
          | .fail error => pure (((Prepared.finished (.fail error), owners), environment), before)
          | .div => pure (((Prepared.finished (.div), owners), environment), before)
          | .ok aborted => ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before)
        | _ => pure (((Prepared.finished (.ok none), owners), environment), before)) := by
  simp only [prepare, StateT.run_bind, StateT.run_get, pure_bind]
  cases selected : owners[index]? with
  | none => rfl
  | some owner =>
    cases phase : owner.phase with
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state <;> simp only [phase, aborted] <;> rfl
    | fresh => simp only [phase]; rfl
    | freshWithCoins oneTime => simp only [phase]; rfl
    | established completed => simp only [phase]; rfl
    | aborted control => simp only [phase]; rfl

/-- Every actual authenticated whole-preparation result supplies the current lookup and saved address internally. -/
theorem finish_prepare_address {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((((prepare setup index packet).run owners).run environment).run before))
    (selected : result.1.1.1 = .authenticated saved scalar authenticated) :
    ∃ current, result.1.1.2[index]? = some current ∧ current.worldOwner = saved.worldOwner := by
  have impossible (reply : RustM (Option Pqxdh.Bytes))
      (held : result ∈ support (pure (((Prepared.finished reply, owners), environment), before) : OracleComp ServiceSpec _)) : False := by
    have same : result = (((Prepared.finished reply, owners), environment), before) := by simpa using held
    cases same
    cases selected
  rw [finish_prepare_run] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact False.elim (impossible _ supported)
  | some owner =>
    cases phase : owner.phase with
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact False.elim (impossible _ supported)
      | div =>
        simp only [found, phase, aborted] at supported
        exact False.elim (impossible _ supported)
      | ok control =>
        simp only [found, phase, aborted] at supported
        exact finish_active_address setup index owner oneTime pending control packet owners environment before
          result saved scalar authenticated found supported selected
    | fresh =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | freshWithCoins oneTime =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | established completed =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | aborted control =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPhaseOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPhaseOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_phase_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_phase_address
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_authenticated
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_address
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_address

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.authentication_program_owners]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_address includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_authenticated,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_phase_address]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_address includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_address]
