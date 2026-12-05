-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
/-! The actual Server replay, native state and Current callbacks surround the candidate-free word agreement. Private marker realization is local to the callback; actual reservation and retention use the complete original Current interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame observe outcome)
open RegistrationNativePlatformPublicAdapterArchivalWordEntry (initial)
variable {n : Nat} {KemSK E : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

noncomputable def begin (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM Frame) := do
  let before ← RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get
  if before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then
    pure (.ok ⟨.Rejected .None, initial⟩)
  else
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server before.server.control .Fresh authenticated)

private theorem get_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (marker : Word) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get))).run marker =
      (fun reply => (reply, marker)) <$> RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get := rfl

/-- Actual replay membership chooses the exact same rejection or complete word agreement, while retaining the native state callbacks. -/
theorem begin_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) :
    observe <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run initial =
      outcome candidate <$> begin checks authenticated := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.begin, simulateQ_bind, StateT.run_bind,
    get_realize, bind_map_left, map_bind, begin]
  congr 1
  funext before
  rw [RegistrationReplaySchedule.begin_eq]
  split
  · rfl
  · rw [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement_program,
      ← simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize, simulateQ_map]

noncomputable def finish (result : RustM agreement.AgreementEffect) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  match result with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.ServerComplete accepted) => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (.retain accepted)
  | .ok _ => pure (.ok none)

noncomputable def finishWord (result : RustM Frame) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  match result with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok frame => finish (.ok frame.skeleton)

noncomputable def finishObserved (result : RustM (agreement.AgreementEffect × Word)) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  finish (Prod.fst <$> result)

/-- Retention observes the actual completed agreement and never depends on the private opaque-word representation. -/
theorem finish_outcome (candidate : PqxdhKemIndCca.MlKemSharedSecret) (result : RustM Frame) :
    finishObserved (n := n) (source := source) (E := E) (KemSK := KemSK) (outcome candidate result) = finishWord result := by
  cases result with
  | fail error | div => rfl
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> rfl

noncomputable def sourceFinish (result : RustM agreement.AgreementEffect) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  match result with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.ServerComplete accepted) => RegistrationNativePlatformPublicAdapterArchivalRootServer.current (.retain accepted)
  | .ok _ => pure (.ok none)

private theorem finish_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (result : RustM agreement.AgreementEffect) (marker : Word) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (sourceFinish result)).run marker = (fun reply => (reply, marker)) <$> finish result := by
  cases result with
  | fail error | div => rfl
  | ok phase => cases phase <;> rfl

private theorem finish_observe (result : RustM agreement.AgreementEffect × Word) :
    finishObserved (n := n) (source := source) (E := E) (KemSK := KemSK) (observe result) = finish result.1 := by
  rcases result with ⟨result, word⟩
  cases result <;> rfl

/-- The actual one-use retention continuation agrees after the complete replay-controlled word agreement, including every rejected, failed or unfinished branch. -/
theorem begin_retained (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated >>= sourceFinish)).run initial =
      (begin checks authenticated >>= finishWord) := by
  have same := congrArg (fun work => work >>= finishObserved (n := n) (source := source) (E := E) (KemSK := KemSK))
    (begin_realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate checks authenticated)
  simp only [bind_map_left, finish_observe, finish_outcome] at same
  simp only [simulateQ_bind, StateT.run_bind, map_bind, finish_realize, Functor.map_map, id_map']
  exact same

noncomputable def afterAuthentication (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  let before ← RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get
  if before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else do
    let admitted ← RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current .reserve
    if admitted then begin checks authenticated >>= finishWord
    else pure (.ok none)

private theorem current_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) (marker : Word) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.current query)).run marker =
      (fun reply => (reply, marker)) <$> RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query := rfl

/-- Actual stateful reservation and replay membership surround the same word agreement and one-use retention; neither callback is replaced by a pure check. -/
theorem afterAuthentication_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run initial =
      afterAuthentication checks authenticated := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication, simulateQ_bind,
    StateT.run_bind, get_realize, bind_map_left, map_bind, afterAuthentication]
  congr 1
  funext before
  split
  · rfl
  · simp only [simulateQ_bind, StateT.run_bind, map_bind]
    rw [current_realize]
    simp only [bind_map_left]
    congr 1
    funext admitted
    split
    · change Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated >>= sourceFinish)).run initial = _
      exact begin_retained candidate checks authenticated
    · rfl

noncomputable def afterPin (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  match pin with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok .None => pure (.ok none)
  | .ok (.Some pin) => do
      let checked ← RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (.authenticate pin packet)
      match checked with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (_events, .Accepted authenticated) => afterAuthentication checks authenticated
      | .ok _ => pure (.ok none)

/-- Actual mandatory authentication, emitted authentication events, pin rejection and failure surround the same retained-token word continuation. -/
theorem afterPin_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run initial =
      afterPin checks packet pin := by
  cases pin with
  | fail error | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin, simulateQ_bind,
        StateT.run_bind, map_bind, afterPin]
      rw [current_realize]
      simp only [bind_map_left]
      congr 1
      funext checked
      cases checked with
      | fail error | div => rfl
      | ok output =>
        rcases output with ⟨events, result⟩
        cases result <;> first | rfl | exact afterAuthentication_realize candidate checks _

noncomputable def accept (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  let pin ← RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current .pin
  afterPin checks packet pin

/-- Complete actual Accept realizes the candidate-free word client through its actual pin, authentication, replay, reservation and retained native token callbacks. -/
theorem accept_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept checks packet)).run initial =
      accept checks packet := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.accept, simulateQ_bind, StateT.run_bind,
    map_bind, accept]
  rw [current_realize]
  simp only [bind_map_left, afterPin_realize]

noncomputable def typedAccept (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify fun before =>
    {before with parsedAccepts := before.parsedAccepts + 1}
  accept checks packet

/-- The actual typed parsed-attempt increment precedes the whole retained-token symbolic Accept, with no dropped native counter update. -/
theorem typedAccept_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run initial =
      typedAccept checks packet := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept, simulateQ_bind,
    StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify_realize,
    bind_map_left, map_bind, accept_realize, typedAccept]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.begin_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.begin_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.finish_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.finish_outcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.begin_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.begin_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.accept_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.accept_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
