-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure
/-! Root-reference Current admission exposes only control/replay metadata, actual public pin/authentication replies and reservation results. Full native getters and retained root values are confined to the private source implementation. The executable entry preserves the original order and repetitions of every source capability call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
variable {n : Nat} {KemSK E Value : Type} {mlSource : RegistrationNativeMldsa.Source}
abbrev Source := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)

structure View where
  control : pqxdh.ServerState
  consumed : RegistrationReplaySchedule.State

inductive Request where
  | view
  | tick
  | pin
  | authenticate (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
  | reserve

abbrev Boundary : OracleSpec Request
  | .view => View
  | .tick => Unit
  | .pin => RustM (core.option.Option session.ServerAuthenticationPin)
  | .authenticate _ _ => RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication)
  | .reserve => Bool
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec + Boundary

def retainLift : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec (OracleComp Spec) :=
  fun query => (Spec.query (.inl query) : OracleComp Spec _)
def boundary (query : Request) : OracleComp Spec (Boundary.Range query) := (Spec.query (.inr query) : OracleComp Spec _)

noncomputable def value : QueryImpl Boundary (OracleComp (Source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)))
  | .view => (fun before => (⟨before.server.control, before.server.consumed⟩ : View)) <$>
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get
  | .tick => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify fun before =>
      {before with parsedAccepts := before.parsedAccepts + 1}
  | .pin => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current .pin
  | .authenticate pin packet => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (.authenticate pin packet)
  | .reserve => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current .reserve

noncomputable def source (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl Spec (StateT Roots (OracleComp (Source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK))))
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source checks query
  | .inr query => StateT.lift (value query)

def begin (authenticated : registration.AuthenticatedInit) : OracleComp Spec (RustM (Option Nat)) := do
  let before ← boundary .view
  if before.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else simulateQ retainLift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client before.control .Fresh authenticated)

private theorem retain_source (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec Value) (roots : Roots) :
    (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (simulateQ retainLift work)).run roots =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source checks) work).run roots := by
  rw [← QueryImpl.simulateQ_compose]
  have same : (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks ∘ₛ retainLift) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source checks := by
    funext query previous
    simp only [QueryImpl.compose, retainLift, simulateQ_spec_query, source]
  rw [same]

/-- Literal replay membership, the complete actual agreement and one-use retention are recovered with no root-bearing native getter exposed to the executable Current client. -/
theorem begin_source (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (begin authenticated)).run roots =
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord) := by
  unfold begin RegistrationNativePlatformPublicAdapterArchivalWordServer.begin
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query, boundary, source, StateT.run_lift, value,
    map_bind, bind_map_left, bind_assoc, pure_bind]
  apply bind_congr
  intro before
  split_ifs with consumed
  · rfl
  · rw [retain_source, RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.client]

def afterAuthentication (authenticated : registration.AuthenticatedInit) : OracleComp Spec (RustM (Option Nat)) := do
  let before ← boundary .view
  if before.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else do
    let admitted ← boundary .reserve
    if admitted then begin authenticated else pure (.ok none)

/-- Both literal replay checks and stateful reservation retain their original order, repetitions and all refusal/effect paths around root-reference retention. -/
theorem afterAuthentication_source (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (afterAuthentication authenticated)).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated := by
  unfold afterAuthentication RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query, boundary, source, StateT.run_lift, value,
    map_bind, bind_map_left, bind_assoc, pure_bind]
  apply bind_congr
  intro before
  split_ifs with consumed
  · rfl
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, source,
      StateT.run_lift, value, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro admitted
    cases admitted <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      simulateQ_pure, StateT.run_pure, map_pure, begin_source]

def afterPin (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    OracleComp Spec (RustM (Option Nat)) := match pin with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok .None => pure (.ok none)
  | .ok (.Some pin) => do
      let checked ← boundary (.authenticate pin packet)
      match checked with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (_events, .Accepted authenticated) => afterAuthentication authenticated
      | .ok _ => pure (.ok none)

def accept (packet : registration.InitPacket) : OracleComp Spec (RustM (Option Nat)) := do
  let pin ← boundary .pin
  afterPin packet pin

def typedAccept (packet : registration.InitPacket) : OracleComp Spec (RustM (Option Nat)) := do
  boundary .tick
  accept packet

/-- Actual pin, mandatory authentication results and emitted source events retain every branch around the root-reference Current client. -/
theorem afterPin_source (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (afterPin packet pin)).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin := by
  cases pin with
  | fail error => rfl
  | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some pin =>
      unfold afterPin RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin
      rw [simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_spec_query, boundary, source, StateT.run_lift, value,
        map_bind, bind_assoc, pure_bind]
      apply bind_congr
      intro checked
      cases checked with
      | fail error => rfl
      | div => rfl
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated => exact afterAuthentication_source checks authenticated roots
        all_goals rfl

/-- The complete source Accept callback has the identical optional SDK handle with every pin/authentication/replay/reservation/native primitive effect retained, exposing no root-valued Current capability. -/
theorem accept_source (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (accept packet)).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet := by
  unfold accept RegistrationNativePlatformPublicAdapterArchivalWordServer.accept
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query, boundary, source, StateT.run_lift, value,
    map_bind, bind_assoc, pure_bind]
  exact bind_congr fun pin => afterPin_source checks packet pin roots

/-- The literal parsed-attempt counter update and entire typed source Accept are recovered from a root-reference client whose native getter returns only control/replay metadata. No caller whole-run, source, admission or root equation is needed. -/
theorem typedAccept_source (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (typedAccept packet)).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet := by
  unfold typedAccept RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query, boundary, source, StateT.run_lift, value,
    map_bind, bind_assoc, pure_bind]
  exact bind_congr fun _ => accept_source checks packet roots

/-- The actual current typed source Accept, under its existing private candidate realization, has exactly this root-reference client. Neither the candidate nor the native root map is an argument to executable typedAccept. -/
theorem typedAccept_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (roots : Roots) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial =
      Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (typedAccept packet)).run roots :=
  (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize candidate checks packet).trans
    (typedAccept_source checks packet roots).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_realize
