-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerPhase
import BeaconcryptCore.Computational.RegistrationBeaconReferenceNativeFinish

/-! Actual selected-owner finish consumes InitSent before parsing or authenticating a response. Every subsequent native root/open/install continuation retains a terminal phase. Existing terminal owners reject without restoring InitSent; optional failures keep their actual reached state. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish
open PqxdhServerAuthExperiment (Setup)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceCompiler (SelectedOwner Spec)
open RegistrationNativeSecretWordLifecycleOwnerPhase (Terminal)
variable {n : Nat} {ι KemSK Value Next : Type} {base : OracleSpec ι}
variable {source : RegistrationNativeMldsa.Source}

private abbrev M (n : Nat) (KemSK : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationBeaconReferenceCompletion.M (target := Spec n KemSK) (Auxiliary := RegistrationServerRoleBackend.State) source

private def Keeps (work : M n KemSK source Value) : Prop :=
  ∀ owner env result, Terminal owner.phase → result ∈ support ((work.run owner).run env) →
    Terminal result.1.2.phase

private theorem pure_keeps (value : Value) : Keeps (pure value : M n KemSK source Value) := by
  intro owner env result valid supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact valid

private theorem bind_keeps (work : M n KemSK source Value) (next : Value → M n KemSK source Next)
    (first : Keeps work) (rest : ∀ value, Keeps (next value)) : Keeps (work >>= next) := by
  intro owner env result valid supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  exact rest middle.1.1 middle.1.2 middle.2 result (first owner env middle valid reached) continued

private theorem env_keeps (work : StateT (EnvState RegistrationServerRoleBackend.State) (OracleComp (Spec n KemSK)) Value) :
    Keeps (StateT.lift work : M n KemSK source Value) := by
  intro owner env result valid supported
  simp only [StateT.run_lift, StateT.run_map, bind_pure_comp, support_map] at supported
  obtain ⟨returned, _reached, equal⟩ := supported
  cases equal
  exact valid

private theorem get_keeps : Keeps (get : M n KemSK source (SelectedOwner source)) := by
  intro owner env result valid supported
  simp only [StateT.run_get, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact valid

private theorem phase_keeps (phase : RegistrationNativeBeaconFrontend.Phase) (terminal : Terminal phase) :
    Keeps ((modify fun owner : SelectedOwner source => { owner with phase }) : M n KemSK source Unit) := by
  intro owner env result _valid supported
  simp only [StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact terminal

private theorem abort_keeps (owner : SelectedOwner source) :
    Keeps (RegistrationBeaconReferenceFinish.abort owner : M n KemSK source Unit) :=
  bind_keeps _ _ (env_keeps _) (fun _ => pure_keeps _)

private theorem abort_return_keeps (owner : SelectedOwner source) (value : Value) :
    Keeps (RegistrationBeaconReferenceFinish.abort owner *> pure value : M n KemSK source Value) :=
  bind_keeps _ _ (abort_keeps owner) (fun _ => pure_keeps _)

private theorem complete_keeps (setup : Setup base KemSK) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) :
    Keeps (RegistrationBeaconReferenceFinish.complete setup.source owner ready : M n KemSK source (RustM (Option Pqxdh.Bytes))) := by
  apply bind_keeps _ _ (env_keeps _)
  intro completed
  cases completed with
  | fail error | div => exact abort_return_keeps owner _
  | ok result => cases result with
    | Err error => exact abort_return_keeps owner _
    | Ok completed => exact bind_keeps _ _ (phase_keeps (.established completed) trivial) (fun _ => pure_keeps _)

private theorem after_keeps (setup : Setup base KemSK) (owner : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) :
    Keeps (RegistrationBeaconReferenceNativeContinuation.afterPrepared setup.source owner result : M n KemSK source (RustM (Option Pqxdh.Bytes))) := by
  cases result with
  | fail error | div => exact abort_return_keeps owner _
  | ok result => cases result with
    | none => exact abort_return_keeps owner _
    | some ready => exact complete_keeps setup owner ready

/-- The reference finish continuation after preparation keeps a terminal owner terminal on every branch, including the rejected one (which returns at once). -/
theorem continuation_terminal (setup : Setup base KemSK) (owner current : SelectedOwner source)
    (prepared : RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationBeaconReferenceRoot.Ready))
    (env : EnvState RegistrationServerRoleBackend.State)
    (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState RegistrationServerRoleBackend.State)
    (valid : Terminal current.phase)
    (supported : result ∈ support ((((match prepared with
        | .fail error => RegistrationBeaconReferenceFinish.abort owner *> pure (.fail error)
        | .div => RegistrationBeaconReferenceFinish.abort owner *> pure .div
        | .ok .rejected => pure (.ok none)
        | .ok (.finished none) => RegistrationBeaconReferenceFinish.abort owner *> pure (.ok none)
        | .ok (.finished (some ready)) => RegistrationBeaconReferenceFinish.complete setup.source owner ready :
          M n KemSK source (RustM (Option Pqxdh.Bytes)))).run current).run env)) :
    Terminal result.1.2.phase := by
  cases prepared with
  | fail error | div => exact abort_return_keeps owner _ current env result valid supported
  | ok outcome => cases outcome with
    | rejected => exact pure_keeps _ current env result valid supported
    | finished ready => cases ready with
      | none => exact abort_return_keeps owner _ current env result valid supported
      | some ready => exact complete_keeps setup owner ready current env result valid supported

private theorem root_phase_keeps (setup : Setup base KemSK) (owner : SelectedOwner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    Keeps (RegistrationBeaconReferenceNativePhase.phase setup owner oneTime authenticated : M n KemSK source (RustM (Option Pqxdh.Bytes))) :=
  bind_keeps _ _ (env_keeps _) (fun result => after_keeps setup owner result)

/-- The continuation after authentication for an owner stored as `.initSent pending oneTime`; a pre-verification rejection writes that phase back (upstream c5ed42a8). -/
private noncomputable def afterAuthentication (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (owner : SelectedOwner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : Option registration.ResponsePacket) : M n KemSK source (RustM (Option Pqxdh.Bytes)) := do
  let authenticated ← StateT.lift (StateT.lift (simulateQ RegistrationBeaconReferenceCompiler.effect
    (simulateQ (RegistrationAuthenticationCompiler.callbacks setup.source.crypto source.verify)
      (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value)))))
  match authenticated with
  | .fail error => RegistrationBeaconReferenceFinish.abort owner *> pure (.fail error)
  | .div => RegistrationBeaconReferenceFinish.abort owner *> pure .div
  | .ok (.Err (.Rejected _)) => modify (fun current => { current with phase := .initSent pending oneTime }) *> pure (.ok none)
  | .ok (.Err (.Aborted _)) => RegistrationBeaconReferenceFinish.abort owner *> pure (.ok none)
  | .ok (.Ok accepted) => RegistrationBeaconReferenceNativePhase.phase setup owner oneTime accepted

/-- Every finish from an already terminal actual owner remains terminal on all returned branches. -/
theorem reference_terminal (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState RegistrationServerRoleBackend.State)
    (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState RegistrationServerRoleBackend.State)
    (valid : Terminal owner.phase) (supported : result ∈ support
      (((RegistrationBeaconReferenceFinish.finish (n := n) setup source packet).run owner).run env)) :
    Terminal result.1.2.phase := by
  cases phase : owner.phase <;> simp only [phase, Terminal] at valid
  all_goals
    simp only [RegistrationBeaconReferenceFinish.finish, StateT.run_bind, StateT.run_get,
      pure_bind, phase, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simp only [phase, Terminal]

/-- Restated for c5ed42a8: after the native aborted-state move, a finish either leaves InitSent irrevocably consumed (every failure after the pinned signature verifies, and every success), or rejects the response before verification and returns `.ok none` with the owner exactly as it was. -/
theorem reference_consumes (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState RegistrationServerRoleBackend.State)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (aborted : pqxdh.BeaconAborted)
    (sent : owner.phase = .initSent pending oneTime) (moved : pending.aborted_state = .ok aborted)
    (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState RegistrationServerRoleBackend.State)
    (supported : result ∈ support
      (((RegistrationBeaconReferenceFinish.finish (n := n) setup source packet).run owner).run env)) :
    Terminal result.1.2.phase ∨ (result.1.1 = .ok none ∧ result.1.2 = owner) := by
  rw [RegistrationBeaconReferenceNativeFinish.reference_factor] at supported
  simp only [RegistrationBeaconReferenceNativeFinish.incoming, StateT.run_bind, StateT.run_get,
    pure_bind, sent, moved, StateT.run_modify] at supported
  change result ∈ support (((afterAuthentication setup source owner pending oneTime packet).run
    { owner with phase := .aborted aborted }).run env) at supported
  simp only [afterAuthentication, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  have unchanged : middle.1.2 = { owner with phase := .aborted aborted } := by
    simp only [StateT.run_lift, StateT.run_map, bind_pure_comp, support_map] at reached
    obtain ⟨_, _, equal⟩ := reached
    rw [← equal]
  rcases middle with ⟨⟨reply, current⟩, currentEnv⟩
  dsimp only at unchanged continued
  subst unchanged
  have abortedTerminal : Terminal ({ owner with phase := .aborted aborted } : SelectedOwner source).phase := trivial
  cases reply with
  | fail error | div => exact .inl (abort_return_keeps owner _ _ _ result abortedTerminal continued)
  | ok reply => cases reply with
    | Err failure => cases failure with
      | Rejected _ =>
          simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at continued
          subst continued
          refine .inr ⟨rfl, ?_⟩
          cases owner
          simp only at sent
          subst sent
          rfl
      | Aborted _ => exact .inl (abort_return_keeps owner _ _ _ result abortedTerminal continued)
    | Ok accepted => exact .inl (root_phase_keeps setup owner oneTime accepted _ _ result abortedTerminal continued)

end BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.reference_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.reference_terminal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.reference_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.reference_consumes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.continuation_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerFinish.continuation_terminal
