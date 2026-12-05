-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation
/-! Actual Beacon Finish evaluates initial/typed KDFs before the old ambient oracle. This additive source factory reifies those requests explicitly, retaining their local owner/environment state, every literal abort/install effect and the same canonical cell address. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon
open PqxdhServerAuthExperiment (Setup)
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion (ViewedRO)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev OldSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Spec := OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK) + ViewedRO
abbrev M (Value : Type) := StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) Value

def embed : QueryImpl (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)

noncomputable def forget (setup : Setup base KemSK) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (OracleComp (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query
  | .inr request => pure (productionStream setup.source.crypto request.address)

noncomputable def liftRoot
    (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners env =>
  simulateQ embed ((work.run owners).run env)

noncomputable def liftOld (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value :=
  liftRoot (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld work)

noncomputable def lower (setup : Setup base KemSK)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners env =>
  simulateQ (forget setup) ((work.run owners).run env)

private theorem embed_source (setup : Setup base KemSK) (work : OracleComp (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) :
    simulateQ (forget setup) (simulateQ embed work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, embed, forget, ih]

/-- Untouched actual owner/environment computations remain literal original source work under view erasure. -/
theorem liftRoot_source (setup : Setup base KemSK)
    (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) :
    lower setup (liftRoot work) = work := by
  funext owners env
  exact embed_source setup ((work.run owners).run env)

noncomputable def record (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationRecordPrimitives.Spec (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) := by
  classical
  exact fun query => match query with
  | .initialKdf request => if request.info = ratchet.INITIAL_RATCHET_INFO then do
      StateT.lift (modify fun env => {env with recordRequests := env.recordRequests ++ [.initialKdf]})
      let output ← StateT.lift (StateT.lift ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inr ⟨.initial64, RawCtxKdfRequestTable.initialAddress request⟩)))
      pure (.Some (RawCtxKdfRequestTable.initialResponse output))
    else liftOld (RegistrationNativeBeaconFrontend.record setup wire (.initialKdf request))
  | .ratchetKdf request => do
      StateT.lift (modify fun env => {env with recordRequests := env.recordRequests ++ [.ratchetKdf]})
      let output ← StateT.lift (StateT.lift ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inr ⟨.typed76, RawCtxKdfRequestTable.address request⟩)))
      pure (.Some (RawCtxKdfRequestTable.fullResponse output))
  | query => liftOld (RegistrationNativeBeaconFrontend.record setup wire query)

/-- Each actual Beacon first-record KDF is explicitly viewed before its lookup, with the same owner/environment/request journal; malformed and other source leaves retain their literal original behavior. -/
theorem record_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Spec.Domain) :
    lower setup (record (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) setup wire query) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.record setup wire query) := by
  cases query with
  | initialKdf request =>
    by_cases canonical : request.info = ratchet.INITIAL_RATCHET_INFO
    · rcases request with ⟨input, info⟩
      simp only at canonical
      subst info
      funext owners env
      simp only [lower, record, ite_true, StateT.run, StateT.monad_bind_def, StateT.bind,
        StateT.lift, StateT.monad_pure_def, StateT.pure, pure_bind,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, forget, RawCtxKdfRequestTable.initialResponse_source]
      rfl
    · simp only [record, canonical, ite_false, liftOld, liftRoot_source]
  | ratchetKdf request =>
    funext owners env
    simp only [lower, record, StateT.run, StateT.monad_bind_def, StateT.bind,
      StateT.lift, StateT.monad_pure_def, StateT.pure, pure_bind,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, forget, RawCtxKdfRequestTable.fullResponse_source]
    rfl
  | _ => exact liftRoot_source setup _

private theorem lower_bind (setup : Setup base KemSK)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next) :
    lower setup (work >>= next) = lower setup work >>= fun value => lower setup (next value) := by
  funext owners env
  simp only [lower, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

private theorem lower_pure (setup : Setup base KemSK) (value : Value) :
    lower setup (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) = pure value := rfl

private theorem liftOld_source (setup : Setup base KemSK) (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) :
    lower setup (liftOld (E := E) work) = RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld work :=
  liftRoot_source setup _

/-- The entire first-record controller preserves all actual optional native replies, owner/environment fields and source failure paths after production-cell interpretation. -/
theorem record_program_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    lower setup (simulateQ (record (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) setup wire) work) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
        (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, lower_pure, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, lower_bind, record_source,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind, ih]

noncomputable def afterAgreement (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (agreed : RustM agreement.AgreementEffect) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) :=
  match agreed with
  | .fail error => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
  | .div => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
  | .ok (.BeaconComplete completed) => do
      let opened ← simulateQ (record setup wire) (RegistrationBeaconRecordExecutor.begin completed)
      match opened with
      | .fail error => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.fail error)
      | .div => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure .div
      | .ok (.Err _) => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
      | .ok (.Ok established) => liftOld (RegistrationNativePlatformBeaconFinish.install index owner established)
  | .ok _ => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)

/-- Explicit viewed cells preserve the complete actual first-record/open/abort/install continuation, including failed native replies and source owner/environment updates. -/
theorem afterAgreement_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (agreed : RustM agreement.AgreementEffect) :
    lower setup (afterAgreement (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner agreed) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner agreed) := by
  cases agreed with
  | fail error | div =>
    simp only [afterAgreement, RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement,
      seqRight_eq_bind, lower_bind, liftOld_source, lower_pure,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
  | ok outcome =>
    cases outcome <;> simp only [afterAgreement, RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement,
      seqRight_eq_bind, lower_bind, liftOld_source, lower_pure,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure, record_program_source]
    congr 1
    funext opened
    cases opened with
    | fail error | div =>
      simp only [lower_bind, liftOld_source, lower_pure,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
    | ok result =>
      cases result <;> simp only [lower_bind, liftOld_source, lower_pure,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]

noncomputable def afterAuthentication (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let agreed ← liftRoot (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime)
    (RegistrationAgreementExecutor.beacon accepted))
  afterAgreement setup wire index owner agreed

/-- Mandatory authenticated agreement and the corrected initial-record continuation share their exact real source run after only the operation-kind cell channel is erased. -/
theorem afterAuthentication_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) :
    lower setup (afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime accepted) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication setup wire index owner oneTime accepted := by
  unfold afterAuthentication
  rw [lower_bind, liftRoot_source, RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor]
  congr 1
  funext agreed
  exact afterAgreement_source setup wire index owner agreed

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
        | .ok (.Err (.Rejected _)) => liftOld (RegistrationNativeBeaconFrontend.updatePhase index (.initSent pending oneTime) *> pure (.ok none))
        | .ok (.Err (.Aborted _)) => liftOld (RegistrationNativeBeaconFrontend.abort owner) *> pure (.ok none)
        | .ok (.Ok accepted) => afterAuthentication setup wire index owner oneTime accepted
    | _ => pure (.ok none)

/-- The complete actual corrected Beacon Finish now exposes its initial/typed cell occurrences while retaining mandatory authentication, InitSent consumption, every abort/open/install path and the full owner/environment source state. -/
theorem finish_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    lower setup (finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire index packet) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet := by
  unfold finish RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish
  rw [lower_bind, liftOld_source]
  congr 1
  funext owners
  cases found : owners[index]? with
  | none => dsimp only; rw [lower_pure]
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => simp only [lower_pure]
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div => dsimp only; rw [lower_pure]
      | ok control =>
        dsimp only
        rw [lower_bind, liftOld_source]
        congr 1
        funext unused
        rw [lower_bind, liftOld_source]
        congr 1
        funext authenticated
        cases authenticated with
        | fail error | div => simp only [seqRight_eq_bind, lower_bind, liftOld_source, lower_pure]
        | ok outcome =>
          cases outcome with
          | Err previous => cases previous <;> simp only [seqRight_eq_bind, lower_bind, liftOld_source, lower_pure]
          | Ok accepted => exact afterAuthentication_source setup wire index owner oneTime accepted

noncomputable def beacon
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value := do
  let before ← simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get))
  let result ← (work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world)
  let current ← simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get))
  simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemServerInterface.put
      {current with beacons := result.1.2, server := {current.server with world :=
        (RegistrationWorldAgreementCompiler.join result.2 current.server.world.world.1)}})))
  pure result.1.1

/-- Joining the actual owner/environment state around any locally reified continuation preserves full current native get/put behavior. -/
theorem beacon_source (setup : Setup base KemSK)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (original : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) (same : lower setup work = original) :
    simulateQ (forget setup) (beacon work) = RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon original := by
  simp only [beacon, RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon, simulateQ_bind, embed_source]
  congr 1
  funext before
  have localEq := congrFun (congrFun same before.beacons) (RegistrationWorldAgreementCompiler.erase before.server.world)
  simp only [lower, StateT.run] at localEq
  simp only [StateT.run]
  rw [localEq]
  simp only [simulateQ_pure]

/-- The complete actual corrected Beacon Finish free program reifies every initial/typed KDF occurrence, preserves all native/owner/environment state and internally discharges its entire source correspondence. -/
theorem finish_free_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    simulateQ (forget setup) (beacon (finish (n := n) (source := source) (E := E) setup wire index packet)) =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet) :=
  beacon_source setup _ _ (finish_source setup wire index packet)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.liftRoot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.liftRoot_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.record_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.record_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.afterAgreement_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.afterAgreement_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.afterAuthentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish_free_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish_free_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon
