-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer
/-! Explicit Beacon root calls retain the actual owner/one-time values inside the existing source controller. Real erasure preserves the full owner/environment state, including malformed response handling and the corrected first-record installation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev OldSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev M (Value : Type) := StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) Value
abbrev Lower (Value : Type) := StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))) Value

noncomputable def ofOld (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) :
    Lower (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners environment =>
  simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
    (simulateQ RegistrationNativeKemBeaconCompiler.trusted ((work.run owners).run environment))

noncomputable def liftOld (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners environment =>
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ((ofOld (E := E) work).run owners |>.run environment)

noncomputable def lower (setup : Setup base KemSK) (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) :
    Lower (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners environment =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup) ((work.run owners).run environment)

/-- Lifting an unchanged actual Beacon computation retains its full owner/environment state after real root erasure. -/
theorem liftOld_real (setup : Setup base KemSK) (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) :
    lower setup (liftOld (E := E) work) = ofOld work := by
  funext owners environment
  exact RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _

/-- Real private-root erasure commutes with actual nested-state sequencing. -/
theorem lower_bind (setup : Setup base KemSK)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next) :
    lower setup (work >>= next) = lower setup work >>= fun value => lower setup (next value) := by
  funext owners environment
  simp only [lower, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

/-- The ordinary complete Beacon compiler retains the same nested-state sequencing. -/
theorem ofOld_bind (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Next) :
    ofOld (E := E) (work >>= next) = ofOld work >>= fun value => ofOld (next value) := by
  funext owners environment
  simp only [ofOld, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

noncomputable def agreementCore (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationAgreementExecutor.Spec (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary))
  | .root request => StateT.lift (StateT.lift ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request))))
  | .convertPublic key => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.convertPublic key))
  | .convertSecret role => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.convertSecret role))
  | .generate role => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.generate role))
  | .encapsulate key => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.encapsulate key))
  | .decapsulate ciphertext => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.decapsulate ciphertext))
  | .dh request => liftOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime (.dh request))

/-- Every actual Beacon primitive and the exact root getter retain the owner's real source values and complete nested state. -/
theorem agreementCore_real (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    lower setup (agreementCore (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) =
      ofOld (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime query) := by
  cases query <;> first
    | exact liftOld_real setup _
    | (funext owners environment; rfl)

noncomputable def agreement (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationAgreementExecutor.Spec (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) := fun query => do
  liftOld (RegistrationNativeBeaconFrontend.updateEnv fun environment =>
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query})
  agreementCore setup owner oneTime query

/-- Honest-root reification preserves the complete actual Beacon agreement callback and its request instrumentation. -/
theorem agreement_real (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    lower setup (agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) =
      ofOld (RegistrationNativeBeaconFrontend.agreement setup owner oneTime query) := by
  simp only [agreement, RegistrationNativeBeaconFrontend.agreement, lower_bind, ofOld_bind, liftOld_real, agreementCore_real]

/-- Erasure retains source-pure replies and complete nested state. -/
theorem lower_pure (setup : Setup base KemSK) (value : Value) :
    lower setup (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) = pure value := rfl

/-- Ordinary reification retains source-pure replies and complete nested state. -/
theorem ofOld_pure (value : Value) :
    ofOld (E := E) (pure value : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) = pure value := rfl

/-- The whole extracted Beacon agreement uses its exact actual owner/one-time values through private root reification. -/
theorem agreement_program (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    lower setup (simulateQ (agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work) =
      ofOld (simulateQ (RegistrationNativeBeaconFrontend.agreement setup owner oneTime) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, lower_bind, ofOld_bind, agreement_real, ih]

noncomputable def afterAuthentication (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let agreed ← simulateQ (agreement setup owner oneTime) (RegistrationAgreementExecutor.beacon accepted)
  match agreed with
  | .fail error => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
  | .div => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
  | .ok (.BeaconComplete completed) => do
    let opened ← liftOld (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.begin completed))
    match opened with
    | .fail error => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
    | .div => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
    | .ok (.Err _) => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
    | .ok (.Ok established) => liftOld (RegistrationNativePlatformBeaconFinish.install index owner established)
  | .ok _ => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)

/-- The complete first-record/installation continuation retains every actual failure and successful assigned-ID installation. -/
theorem afterAuthentication_real (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) :
    lower setup (afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime accepted) =
      ofOld (RegistrationNativePlatformBeaconFinish.afterAuthentication setup wire index owner oneTime accepted) := by
  unfold afterAuthentication RegistrationNativePlatformBeaconFinish.afterAuthentication
    RegistrationNativePlatformBeaconFinish.afterAuthenticationWith
  rw [lower_bind, agreement_program, ofOld_bind]
  congr 1
  funext agreed
  cases agreed with
  | fail error | div => simp only [seqRight_eq_bind, lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]
  | ok outcome =>
    cases outcome <;> simp only [seqRight_eq_bind, lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]
    congr 1
    funext opened
    cases opened with
    | fail error | div => simp only [lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]
    | ok outcome => cases outcome <;> simp only [lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]

noncomputable def finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let owners ← liftOld (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source))
  match owners[index]? with
  | none => pure (.ok none)
  | some owner => match owner.phase with
    | .initSent pending oneTime => do
      match pending.aborted_state with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok aborted => do
        liftOld (RegistrationNativeBeaconFrontend.updatePhase index (.aborted aborted))
        let authenticated ← liftOld (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
          (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value)))
        match authenticated with
        | .fail error => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
        | .div => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
        | .ok (.Err (.Rejected _)) => liftOld (RegistrationNativeBeaconFrontend.updatePhase index owner.phase *> pure (.ok none))
        | .ok (.Err (.Aborted _)) => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
        | .ok (.Ok accepted) => afterAuthentication setup wire index owner oneTime accepted
    | _ => pure (.ok none)

/-- The complete corrected Beacon Finish retains the early aborted phase, the restored InitSent after a pre-verification rejection, mandatory authentication, private root derivation, and actual assigned-ID installation through every failure branch. -/
theorem finish_real (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    lower setup (finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire index packet) =
      ofOld (RegistrationNativePlatformBeaconFinish.finish setup source wire index packet) := by
  unfold finish RegistrationNativePlatformBeaconFinish.finish RegistrationNativePlatformBeaconFinish.finishWith
  rw [lower_bind, liftOld_real, ofOld_bind]
  congr 1
  funext owners
  cases found : owners[index]? with
  | none => dsimp only; rw [lower_pure, ofOld_pure]
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => dsimp only; rw [lower_pure, ofOld_pure]
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div => dsimp only; rw [lower_pure, ofOld_pure]
      | ok control =>
        dsimp only
        simp only [lower_bind, ofOld_bind, liftOld_real, seqRight_eq_bind]
        congr 1
        funext ignoredReply
        congr 1
        funext authenticated
        cases authenticated with
        | fail error | div => simp only [lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]
        | ok outcome =>
          cases outcome with
          | Err error => cases error with
            | Rejected _ => simp only [liftOld_real]
            | Aborted _ => simp only [lower_bind, ofOld_bind, liftOld_real, lower_pure, ofOld_pure]
          | Ok accepted => exact afterAuthentication_real setup wire index owner oneTime accepted

noncomputable def beacon
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value := do
  let before ← simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)
  let result ← (work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world)
  let current ← simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemServerInterface.put
      { current with beacons := result.1.2, server := { current.server with world := (RegistrationWorldAgreementCompiler.join result.2 current.server.world.world.1) } }))
  pure result.1.1

/-- Joining the unchanged actual owner/environment fields around a reified controller retains the complete ordinary KEM client. -/
theorem beacon_real (setup : Setup base KemSK)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (original : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (same : lower setup work = ofOld original) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup) (beacon work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon original) := by
  simp only [beacon, RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real]
  congr 1
  funext before
  have localEq := congrFun (congrFun same before.beacons) (RegistrationWorldAgreementCompiler.erase before.server.world)
  simp only [lower, ofOld, StateT.run] at localEq
  simp only [StateT.run]
  rw [localEq]
  simp only [simulateQ_pure]

/-- The complete corrected Finish free client internally discharges its reification equation; no caller controller correspondence is required. -/
theorem finish_free_real (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (beacon (finish (n := n) (source := source) (E := E) setup wire index packet)) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemBeaconCompiler.beacon (RegistrationNativePlatformBeaconFinish.finish setup source wire index packet)) :=
  beacon_real setup _ _ (finish_real setup wire index packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.lower_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.lower_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.lower_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.lower_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish_free_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish_free_real
