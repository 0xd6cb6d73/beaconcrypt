-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordOwners
import BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerPhase

/-! The literal symbolic incoming controller consumes InitSent before optional response authentication, and restores exactly the stored owner when the response is rejected before the pinned signature verifies (upstream c5ed42a8). Root preparation, material opening and installation preserve a terminal phase on every later branch. This is a direct controller proof, independent of any old lifecycle-query cap or source-game substitution. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish
open PqxdhServerAuthExperiment (Setup)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationNativeSecretWordLifecycleOwnerPhase (Terminal)
variable {n : Nat} {ι KemSK Auxiliary Value Next Index : Type} {base : OracleSpec ι}
variable {source : RegistrationNativeMldsa.Source} {spec : OracleSpec Index}

private abbrev M (spec : OracleSpec Index) (Auxiliary : Type) (source : RegistrationNativeMldsa.Source) :=
  StateT (SelectedOwner source) (StateT (EnvState Auxiliary) (OracleComp spec))

private def Keeps (work : M spec Auxiliary source Value) : Prop :=
  ∀ owner env result, Terminal owner.phase → result ∈ support ((work.run owner).run env) → Terminal result.1.2.phase

private theorem pure_keeps (value : Value) : Keeps (pure value : M spec Auxiliary source Value) := by
  intro owner env result valid supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact valid

private theorem bind_keeps (work : M spec Auxiliary source Value) (next : Value → M spec Auxiliary source Next)
    (first : Keeps work) (rest : ∀ value, Keeps (next value)) : Keeps (work >>= next) := by
  intro owner env result valid supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  exact rest middle.1.1 middle.1.2 middle.2 result (first owner env middle valid reached) continued

private theorem env_keeps (work : StateT (EnvState Auxiliary) (OracleComp spec) Value) :
    Keeps (StateT.lift work : M spec Auxiliary source Value) := by
  intro owner env result valid supported
  simp only [StateT.run_lift, StateT.run_map, bind_pure_comp, support_map] at supported
  obtain ⟨returned, _reached, equal⟩ := supported
  cases equal
  exact valid

private theorem phase_keeps (phase : RegistrationNativeBeaconFrontend.Phase) (terminal : Terminal phase) :
    Keeps ((modify fun owner : SelectedOwner source => { owner with phase }) : M spec Auxiliary source Unit) := by
  intro owner env result _valid supported
  simp only [StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact terminal

private theorem material_abort (owner : SelectedOwner source) :
    Keeps (RegistrationNativeSecretWordBeaconMaterial.abort owner : RegistrationNativeSecretWordBeaconMaterial.OwnerM n Auxiliary source Unit) :=
  bind_keeps _ _ (env_keeps _) (fun _ => pure_keeps _)

private theorem material_complete (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (owner : SelectedOwner source)
    (ready : RegistrationNativeSecretWordMessage.BeaconReady) :
    Keeps (RegistrationNativeSecretWordBeaconMaterial.complete hkdf owner ready : RegistrationNativeSecretWordBeaconMaterial.OwnerM n Auxiliary source _) := by
  apply bind_keeps _ _ (env_keeps _)
  intro completed
  have aborted (value : RustM (Option Pqxdh.Bytes)) :
      Keeps (RegistrationNativeSecretWordBeaconMaterial.abort owner *> pure value : RegistrationNativeSecretWordBeaconMaterial.OwnerM n Auxiliary source _) :=
    bind_keeps _ _ (material_abort owner) (fun _ => pure_keeps _)
  cases completed with
  | fail error | div => exact aborted _
  | ok reply => cases reply with
    | Err error => exact aborted _
    | Ok completed => exact bind_keeps _ _ (phase_keeps (.established completed) trivial) (fun _ => pure_keeps _)

private theorem complete_keeps (setup : Setup base KemSK) (owner : SelectedOwner source)
    (ready : RegistrationNativeSecretWordMessage.BeaconReady) :
    Keeps (RegistrationNativeSecretWordBeaconCompiler.complete setup.source owner ready :
      M (RegistrationNativeSecretWordInterface.LocalSpec n KemSK) Auxiliary source _) := by
  intro current env result valid supported
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset RegistrationNativeSecretWordInterface.paired _ supported
  exact material_complete setup.source owner ready current env result valid original

private theorem abort_keeps (owner : SelectedOwner source) :
    Keeps (RegistrationNativeSecretWordBeaconCompiler.abort owner :
      M (RegistrationNativeSecretWordInterface.LocalSpec n KemSK) Auxiliary source Unit) :=
  bind_keeps _ _ (env_keeps _) (fun _ => pure_keeps _)

private noncomputable def afterPrepared (setup : Setup base KemSK) (owner : SelectedOwner source)
    (prepared : RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationNativeSecretWordMessage.BeaconReady)) :
    M (RegistrationNativeSecretWordInterface.LocalSpec n KemSK) Auxiliary source (RustM (Option Pqxdh.Bytes)) :=
  match prepared with
  | .fail error => RegistrationNativeSecretWordBeaconCompiler.abort owner *> pure (.fail error)
  | .div => RegistrationNativeSecretWordBeaconCompiler.abort owner *> pure .div
  | .ok .rejected => pure (.ok none)
  | .ok (.finished none) => RegistrationNativeSecretWordBeaconCompiler.abort owner *> pure (.ok none)
  | .ok (.finished (some ready)) => RegistrationNativeSecretWordBeaconCompiler.complete setup.source owner ready

private theorem after_keeps (setup : Setup base KemSK) (owner : SelectedOwner source)
    (prepared : RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationNativeSecretWordMessage.BeaconReady)) :
    Keeps (afterPrepared (n := n) (Auxiliary := Auxiliary) setup owner prepared) := by
  cases prepared with
  | fail error | div => exact bind_keeps _ _ (abort_keeps owner) (fun _ => pure_keeps _)
  | ok reply => cases reply with
    | rejected => exact pure_keeps _
    | finished reply => cases reply with
      | none => exact bind_keeps _ _ (abort_keeps owner) (fun _ => pure_keeps _)
      | some ready => exact complete_keeps setup owner ready

/-- The finish continuation after preparation keeps a terminal owner terminal on every branch, including the rejected one (which returns at once). -/
theorem continuation_terminal (setup : Setup base KemSK) (owner current : SelectedOwner source)
    (prepared : RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationNativeSecretWordMessage.BeaconReady))
    (env : EnvState Auxiliary) (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary)
    (valid : Terminal current.phase)
    (supported : result ∈ support (((afterPrepared (n := n) setup owner prepared).run current).run env)) :
    Terminal result.1.2.phase :=
  after_keeps setup owner prepared current env result valid supported

attribute [local irreducible] RegistrationNativeSecretWordBeaconCompiler.agreement
  RegistrationResponseExecutor.begin RegistrationAuthenticationCompiler.callbacks

/-- After the actual aborted-state move, the preparation either leaves the owner terminal, or reports a pre-verification rejection with the owner exactly as it was before the call (upstream c5ed42a8). -/
theorem preparation_consumes (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (aborted : pqxdh.BeaconAborted)
    (sent : owner.phase = .initSent pending oneTime) (moved : pending.aborted_state = .ok aborted)
    (result : (RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationNativeSecretWordMessage.BeaconReady) ×
      SelectedOwner source) × EnvState Auxiliary)
    (supported : result ∈ support (((RegistrationNativeSecretWordBeaconCompiler.finishPreparation (n := n) setup source packet).run owner).run env)) :
    Terminal result.1.2.phase ∨ (result.1.1 = .ok .rejected ∧ result.1.2 = owner) := by
  simp only [RegistrationNativeSecretWordBeaconCompiler.finishPreparation, StateT.run_bind,
    StateT.run_get, pure_bind, sent, moved, StateT.run_set, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  have unchanged : middle.1.2 = { owner with phase := .aborted aborted } := by
    simp only [StateT.run_lift, StateT.run_map, bind_pure_comp, support_map] at reached
    obtain ⟨_, _, equal⟩ := reached
    rw [← equal]
  rcases middle with ⟨⟨accepted, current⟩, currentEnv⟩
  dsimp only at unchanged continued
  subst unchanged
  cases accepted with
  | fail error | div =>
      simp only [StateT.run_pure, mem_support_pure_iff] at continued
      subst continued
      exact .inl trivial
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
      | Aborted _ =>
          simp only [StateT.run_pure, mem_support_pure_iff] at continued
          subst continued
          exact .inl trivial
    | Ok authenticated =>
        simp only [StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, support_map, Set.mem_image] at continued
        obtain ⟨_, _, equal⟩ := continued
        subst equal
        exact .inl trivial

/-- An already terminal actual symbolic owner never returns to InitSent through an incoming command. -/
theorem finish_terminal (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary)
    (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary)
    (valid : Terminal owner.phase)
    (supported : result ∈ support (((RegistrationNativeSecretWordBeaconCompiler.finish (n := n) setup source packet).run owner).run env)) :
    Terminal result.1.2.phase := by
  cases phase : owner.phase <;> simp only [phase, Terminal] at valid
  all_goals
    simp only [RegistrationNativeSecretWordBeaconCompiler.finish, StateT.run_bind, StateT.run_get,
      pure_bind, phase, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simp only [phase, Terminal]

/-- Restated for c5ed42a8: after the actual aborted-state move, a finish either leaves the role terminal (every failure after the pinned signature verifies, and every success), or rejects the response before verification and returns `.ok none` with the owner exactly as it was. -/
theorem finish_consumes (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (aborted : pqxdh.BeaconAborted)
    (sent : owner.phase = .initSent pending oneTime) (moved : pending.aborted_state = .ok aborted)
    (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary)
    (supported : result ∈ support (((RegistrationNativeSecretWordBeaconCompiler.finish (n := n) setup source packet).run owner).run env)) :
    Terminal result.1.2.phase ∨ (result.1.1 = .ok none ∧ result.1.2 = owner) := by
  simp only [RegistrationNativeSecretWordBeaconCompiler.finish, StateT.run_bind, StateT.run_get,
    pure_bind, sent, moved, mem_support_bind_iff] at supported
  obtain ⟨middle, prepared, continued⟩ := supported
  rcases preparation_consumes setup packet owner env pending oneTime aborted sent moved middle prepared with
    terminal | ⟨rejected, same⟩
  · exact .inl (after_keeps setup owner middle.1.1 middle.1.2 middle.2 result terminal continued)
  · change result ∈ support (((afterPrepared setup owner middle.1.1).run middle.1.2).run middle.2) at continued
    rw [rejected] at continued
    simp only [afterPrepared, StateT.run_pure, mem_support_pure_iff] at continued
    subst continued
    exact .inr ⟨rfl, same⟩

end BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.finish_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.finish_terminal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.finish_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.finish_consumes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.preparation_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.preparation_consumes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.continuation_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCreditFinish.continuation_terminal
