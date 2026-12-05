-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor
/-! The corrected observed root-aware Beacon controller and its Env-only factor retain the identical source first-record descriptor and all nested state. Owner phase writes are normalized using the actual root-aware phase commutation laws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
open BeaconcryptCore.Refinement
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary A Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Factor" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.M (mlSource := source) (E := E) n KemSK Auxiliary Log
local notation "Logged" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log)

def lift (work : Factor A) : Logged A := fun past owners environment =>
  (fun result => (((result.1, result.2.2), owners), result.2.1)) <$> work.run (environment, past)

private theorem lift_pure (value : A) : lift (pure value : Factor A) = (pure value : Logged A) := rfl

private theorem lift_bind {B : Type} (work : Factor A) (next : A → Factor B) :
    lift (work >>= next) = (lift work >>= fun value => lift (next value)) := by
  funext past owners environment
  simp only [lift, StateT.run, StateT.monad_bind_def, StateT.bind, map_bind, bind_map_left]

private theorem map_apply {X Y T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT T m X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lifted_apply {X T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) :
    (StateT.lift work : StateT T m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem base_lift (work : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.Lower
      (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A) :
    (StateT.lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift work) : Logged A) =
      lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift (Log := Log) work) := by
  funext past owners environment
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift,
    lifted_apply, map_apply, lift, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift,
    StateT.run, Functor.map_map, Prod.map_def, id_eq]

private theorem lift_map {B : Type} (observe : A → B) (work : Factor A) :
    lift (observe <$> work) = observe <$> lift work := by
  simp only [map_eq_pure_bind, lift_bind, lift_pure]

/-- The complete actual root-aware agreement is the identical Env-only factor under private Stage lifting, without changing its collector state. -/
theorem agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec A) :
    (StateT.lift (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
      (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work) : Logged A) =
      lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement
          (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work)) := by
  have handlers := funext (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_lift
    (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
  rw [handlers, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift]
  exact base_lift _

/-- The actual firstRecord note has the identical descriptor and reply in the complete owner/environment controller and the Env-only source factor. -/
theorem first (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (initial : registration.BeaconInitialKdf) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.firstRecord
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note initial =
      lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord
        (n := n) (mlSource := source) (E := E) setup wire note initial) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.firstRecord
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_program]
  have handlers := funext (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record_lift
    (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire)
  rw [handlers, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift]
  funext past owners environment
  change StateT.run (StateT.run _ owners) environment = _
  rw [StateT.run_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_run]
  unfold lift RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord
  simp only [StateT.run, bind_pure_comp, Functor.map_map]

/-- The same actual optional completed Beacon and original first-record Stage survive the complete root-aware begin operation. -/
theorem record (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (agreed : agreement.BeaconAgreement) :
    RegistrationNativeFinishFactor.collapse <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.record
        (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note agreed =
      lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement
        (n := n) (mlSource := source) (E := E) setup wire note (.ok (.BeaconComplete agreed))) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.record
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement
  dsimp only
  cases started : registration.begin_beacon_completion agreed with
  | fail error | div => simp only [map_pure, RegistrationNativeFinishFactor.collapse, lift_pure]
  | ok initial =>
    dsimp only
    rw [first, ← lift_map]

private theorem pure_apply {X T : Type} {m : Type → Type} [Monad m] (value : X) (before : T) :
    (pure value : StateT T m X) before = pure (value, before) := rfl

noncomputable def old (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A) : Logged A :=
  StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld work)

private theorem old_pure (value : A) : old (pure value : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A) = (pure value : Logged A) := rfl

private theorem old_bind {B : Type} (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A)
    (next : A → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary B) :
    old (E := E) (Log := Log) (work >>= next) = (old work >>= fun value => old (next value)) := by
  unfold old
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind]
  funext past owners environment
  simp only [StateT.lift, StateT.monad_bind_def, StateT.bind, pure_apply, bind_assoc, pure_bind]

noncomputable def terminal (index : Nat) (owner : Owner source) (reply : RustM RegistrationNativeFinishFactor.Ending) :
    Logged (RustM (Option Pqxdh.Bytes)) := old (RegistrationNativeFinishFactor.terminal index owner reply)

/-- The corrected root-aware agreement and first record retain their actual Stage tape through full abort or known-kernel installation, using the same intermediate root result. -/
theorem accepted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.afterAuthentication
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index owner oneTime authenticated = (do
      let reply ← lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted
        (n := n) (E := E) setup wire note owner oneTime authenticated)
      terminal index owner (RegistrationNativeFinishFactor.Ending.ofResult reply)) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.afterAuthentication
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted
  rw [lift_bind, ← agreement]
  simp only [bind_assoc]
  apply bind_congr
  intro agreed
  cases agreed with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement,
      lift_pure, pure_bind, terminal, RegistrationNativeFinishFactor.Ending.ofResult, RegistrationNativeFinishFactor.terminal, seqRight_eq_bind, old_bind, old_pure]
    rfl
  | ok phase => cases phase with
    | BeaconComplete completed =>
      rw [← record, bind_map_left]
      apply bind_congr
      intro opened
      cases opened with
      | fail error | div =>
        simp only [RegistrationNativeFinishFactor.collapse, terminal, RegistrationNativeFinishFactor.Ending.ofResult, RegistrationNativeFinishFactor.terminal,
          seqRight_eq_bind, old_bind, old_pure]
        rfl
      | ok result => cases result <;>
        simp only [RegistrationNativeFinishFactor.collapse, terminal, RegistrationNativeFinishFactor.Ending.ofResult, RegistrationNativeFinishFactor.terminal,
          seqRight_eq_bind, old_bind, old_pure] <;> rfl
    | _ =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement,
        lift_pure, pure_bind, terminal, RegistrationNativeFinishFactor.Ending.ofResult, RegistrationNativeFinishFactor.terminal, seqRight_eq_bind, old_bind, old_pure]
      rfl

private theorem authentication_call (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    old (E := E) (Log := Log) (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work) =
      lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication
          (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup) work)) := by
  unfold old
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_program]
  have handlers := funext (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication_lift
    (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup)
  rw [handlers, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift]
  exact base_lift _

/-- Restated for c5ed42a8: mandatory authentication, a pre-verification rejection (which writes the stored pending phase back) and every later failure retain the same actual Stage factor followed by the terminal action. -/
theorem authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (phase : owner.phase = .initSent pending oneTime)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    (match reply with
      | .fail error => old (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
      | .div => old (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
      | .ok (.Err (.Rejected _)) => old (RegistrationNativeBeaconFrontend.updatePhase index (.initSent pending oneTime)) *> pure (.ok none)
      | .ok (.Err (.Aborted _)) => old (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
      | .ok (.Ok authenticated) => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.afterAuthentication (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index owner oneTime authenticated) = (do
      let actual ← lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication
        (n := n) (E := E) setup wire note owner oneTime reply)
      terminal index owner actual) := by
  cases reply with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication,
      lift_pure, pure_bind, terminal, RegistrationNativeFinishFactor.terminal, seqRight_eq_bind, old_bind, old_pure]
  | ok result => cases result with
    | Err control => cases control with
      | Rejected _ =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication,
          lift_pure, pure_bind, terminal, RegistrationNativeFinishFactor.terminal, seqRight_eq_bind, old_bind, old_pure, phase]
      | Aborted _ =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication,
          lift_pure, pure_bind, terminal, RegistrationNativeFinishFactor.terminal, seqRight_eq_bind, old_bind, old_pure]
    | Ok authenticated =>
      dsimp only
      rw [accepted setup wire note index owner oneTime authenticated]
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication,
        map_eq_bind_pure_comp, lift_bind, bind_assoc, Function.comp_apply, lift_pure, pure_bind]

/-- Restated for c5ed42a8: the entire current raw authentication/agreement/first-record body, including the pre-verification rejection and all failures, is the same observed factor followed by its actual terminal action. -/
theorem body (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (phase : owner.phase = .initSent pending oneTime)
    (packet : core.option.Option registration.ResponsePacket) :
    (do
      let reply ← old (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) (RegistrationResponseExecutor.begin pending packet))
      match reply with
      | .fail error => old (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
      | .div => old (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
      | .ok (.Err (.Rejected _)) => old (RegistrationNativeBeaconFrontend.updatePhase index (.initSent pending oneTime)) *> pure (.ok none)
      | .ok (.Err (.Aborted _)) => old (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
      | .ok (.Ok authenticated) => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.afterAuthentication (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index owner oneTime authenticated) = (do
      let reply ← lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire note pending packet owner oneTime)
      terminal index owner reply) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
  rw [lift_bind, ← authentication_call]
  simp only [bind_assoc]
  apply bind_congr
  intro reply
  exact authentication setup wire note index owner pending oneTime phase reply

private theorem modify_apply {T : Type} {m : Type → Type} [Monad m] (change : T → T) (before : T) :
    (modify change : StateT T m Unit) before = pure ((), change before) := rfl

/-- The actual early owner phase write commutes through the whole observed factor, with every environment/log/root oracle effect retained. -/
theorem phase_commutes (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) (work : Factor A) :
    (old (RegistrationNativeBeaconFrontend.updatePhase index phase) *> lift work) = (do
      let reply ← lift work
      old (RegistrationNativeBeaconFrontend.updatePhase index phase)
      pure reply) := by
  funext past owners environment
  simp only [seqRight_eq_bind, old, RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld, RegistrationNativeBeaconFrontend.updatePhase,
    StateT.lift, StateT.run, StateT.monad_bind_def, StateT.bind, modify_apply, pure_apply,
    simulateQ_pure, pure_bind, map_pure, bind_pure_comp, Functor.map_map, lift]

noncomputable def active (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : core.option.Option registration.ResponsePacket) : Logged (RustM (Option Pqxdh.Bytes)) := do
  old (RegistrationNativeBeaconFrontend.updatePhase index (.aborted (RegistrationResponse.abortedState pending)))
  let reply ← lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
    (n := n) (E := E) setup wire note pending packet owner oneTime)
  terminal index owner reply

/-- Moving the early-Aborted write after the same observed factor changes no source query, root receipt, actual record Stage or final owner installation. -/
theorem delayed_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : core.option.Option registration.ResponsePacket) :
    active (n := n) (E := E) (Auxiliary := Auxiliary) setup wire note index owner pending oneTime packet = (do
      let reply ← lift (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire note pending packet owner oneTime)
      old (RegistrationNativeBeaconFrontend.updatePhase index (.aborted (RegistrationResponse.abortedState pending)))
      terminal index owner reply) := by
  unfold active
  have commutes := phase_commutes (E := E) (Auxiliary := Auxiliary) (Log := Log) index (.aborted (RegistrationResponse.abortedState pending))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
      (n := n) (E := E) setup wire note pending packet owner oneTime)
  have applied := congrArg (fun operation : Logged (RustM RegistrationNativeFinishFactor.Ending) => operation >>= terminal index owner) commutes
  simpa only [seqRight_eq_bind, bind_assoc, pure_bind] using applied

private theorem old_get (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source) :
    ((old (n := n) (E := E) (Auxiliary := Auxiliary) (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary
      (RegistrationNativeBeaconFrontend.State source))).run past).run owners = pure ((owners, past), owners) := rfl

/-- The actual InitSent branch of the complete observed root-aware Finish is exactly the whole Stage factor with its real early phase write and terminal installation. -/
theorem active_factor (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : Option registration.ResponsePacket) (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source)
    (selected : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index packet).run past).run owners =
      ((active (n := n) (E := E) (Auxiliary := Auxiliary) setup wire note index owner pending oneTime
        (match packet with | none => .None | some value => .Some value)).run past).run owners := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish active
  change ((old (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary
    (RegistrationNativeBeaconFrontend.State source)) >>= _).run past).run owners = _
  rw [StateT.run_bind, StateT.run_bind, old_get, pure_bind]
  simp only [selected, phase, RegistrationResponseNormal.aborted_exact]
  have factored := body (n := n) (E := E) (Auxiliary := Auxiliary) setup wire note index owner pending oneTime phase
    (match packet with | none => .None | some value => .Some value)
  have applied := congrArg (fun operation : Logged (RustM (Option Pqxdh.Bytes)) =>
    ((old (RegistrationNativeBeaconFrontend.updatePhase index (.aborted (RegistrationResponse.abortedState pending))) *> operation).run past).run owners) factored
  simp only [seqRight_eq_bind, old] at applied ⊢
  convert applied using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.phase_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.phase_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.delayed_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.delayed_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active_factor
