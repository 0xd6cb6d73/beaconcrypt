-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialClientNatural
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTargetEvent

/-! The original initial eligibility and witness use only the actual saved opening's public token/roster view and unchanged history. This pure forward factor retains every original public, structural, alias and key gate; it neither reconstructs the private opening nor assumes an event/source/invariant certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Root : Type}

open Classical in
/-- The original public J uses the SAME saved token presence and pre-Build initial transcript. -/
noncomputable def publicGate (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (before : State Root source KemSK) : Bool :=
  before.selected.any fun dispatch => decide (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.PublicJ crypto
    (RegistrationNativeWire.ledgerCodec wire) ⟨dispatch.session,
      (dispatch.opening.tokens dispatch.session).isSome, dispatch.publicBefore⟩)

open Classical in
/-- Decode the original witness from the SAME saved token and ordered public roster, retaining every original Option/bound and initial blocked root value. -/
noncomputable def witness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : State RatchetChain source KemSK) :
    Option (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget) := do
  let dispatch ← before.selected
  let root ← dispatch.opening.tokens dispatch.session
  let transcript := RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore
  let accept ← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript dispatch.session
  let publicKey ← RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
    (RegistrationNativeWire.ledgerCodec wire) transcript dispatch.session
  let creation ← dispatch.opening.roster.keys.findIdx? fun key => decide (key = publicKey)
  if creation < dispatch.opening.roster.keys.length then
    if acceptFits : accept < budget.accept then
      if creationFits : creation < budget.capacity then
        some ⟨(⟨accept, acceptFits⟩, ⟨creation, creationFits⟩), dispatch.session, creation, root,
          RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks crypto root⟩
      else none
    else none
  else none

/-- Pure original public-J identity under the explicit native forward projection. -/
theorem public_gate_native (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    publicGate crypto wire (nativeView before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientJ crypto wire before := by
  simp only [publicGate, nativeView, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientJ]
  cases before.selected <;> rfl

/-- Pure original witness identity retains the SAME root, owner bounds and every blocked initial value; no saved-opening inverse is needed. -/
theorem witness_native (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    witness crypto wire budget (nativeView before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness crypto wire budget before := by
  simp only [witness, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness, nativeView]
  cases before.selected with
  | none => rfl
  | some dispatch =>
    dsimp only [Option.map, Option.bind, dispatchView, sourceView,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster]
    simp only [Option.bind_eq_bind, Option.bind_some, List.length_map]

open Classical in
/-- Original initial freshness retains ALL structural successful-read exclusions and ALL disclosed aliases/root-input blocks through the SAME cumulative history. -/
noncomputable def eligible (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : State RatchetChain source KemSK) : Bool :=
  publicGate crypto.crypto wire before && decide (∃ w, witness crypto wire budget before = some w ∧
    RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w before.lower.history)

open Classical in
/-- The unchanged original eligible/winning event keeps its selected session coordinate and actual returned application answer. -/
noncomputable def event {Result : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Result → Bool) (bit : Bool) (value : Result) (before : State RatchetChain source KemSK) : Bool :=
  (if winning then eligible crypto wire budget before && decide (guess value = bit) else eligible crypto wire budget before) &&
    decide (∃ w, witness crypto wire budget before = some w ∧ w.session = target)

/-- The original sticky flag is retained explicitly in the final initial decision. -/
noncomputable def decision {Result : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Result → Bool) (bit : Bool) (value : Result) (before : State RatchetChain source KemSK) : Bool :=
  !before.lower.flag && event crypto wire budget target winning guess bit value before

/-- Every original eligibility gate factors exactly through the actual saved forward view and unchanged history. -/
theorem eligible_native (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    eligible crypto wire budget (nativeView before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligible crypto wire budget before := by
  simp only [eligible, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligible,
    public_gate_native, witness_native]
  rfl

/-- The exact original targeted eligible/winning event is retained, with no GhostInv, Linked or source/event premise. -/
theorem event_native {Result : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Result → Bool) (bit : Bool) (value : Result)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    event crypto wire budget target winning guess bit value (nativeView before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEvent crypto wire budget target winning guess bit value before := by
  simp only [event, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEvent,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligibleCorrect, eligible_native, witness_native]

/-- The COMPLETE original initial decision, including sticky flag, is the pure forward decision above. -/
theorem decision_native {Result : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Result → Bool) (bit : Bool) (value : Result)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    decision crypto wire budget target winning guess bit value (nativeView before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision crypto wire budget target winning guess bit value before := by
  simp only [decision, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision, event_native]
  rfl

/-- The literal byte initial client has the prescribed local discipline under its COMPLETE original decision and known-history candidates. -/
theorem client {Result ObsT : Type} (lastOf : ObsT → Option RatchetChain) (refused : Option Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Result → Bool) (bit : Bool) :
    SlotClient (initialG (source := source) (KemSK := KemSK) lastOf refused bit) State.lower refused
      (fun result => decision crypto wire budget target winning guess bit result.1 result.2) client_candidates :=
  initial_client_selected lastOf refused bit (fun result => event crypto wire budget target winning guess bit result.1 result.2)

/-- The literal handle initial client satisfies the SAME discipline under the realized original event, while its actual core/history and candidate list remain handle-side. No injectivity or event certificate is used. -/
theorem handle_client {Result ObsT : Type}
    (f : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle → RatchetChain)
    (lastOf : ObsT → Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) (refused : Option Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Result → Bool) (bit : Bool) :
    SlotClient (initialG (source := source) (KemSK := KemSK) lastOf refused bit) State.lower refused
      (fun result => decision crypto wire budget target winning guess bit result.1 (Natural.mapState f result.2)) client_candidates :=
  initial_client_selected lastOf refused bit
    (fun result => event crypto wire budget target winning guess bit result.1 (Natural.mapState f result.2))

/-- Candidate values retain the ENTIRE original disclosed history, including material keys and all root-input blocks under aliases. -/
theorem candidates_native {Result : Type} (value : Result)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    client_candidates (value, nativeView before) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] before.lower.history).map RawCtxSelectedQueryTrace.rootVector := rfl

/-- Realizing the original event changes no actual history/candidate value; the handle client uses its SAME cumulative evidence. -/
theorem handle_candidates {Result : Type} (value : Result)
    (f : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle → RatchetChain)
    (before : State RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK) :
    client_candidates (value, Natural.mapState f before) = client_candidates (value, before) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.publicGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.publicGate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.public_gate_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.public_gate_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.client
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.handle_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.handle_client
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.candidates_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.candidates_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.handle_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.handle_candidates


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness_native includes [
  List.length_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.publicGate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.public_gate_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.eligible_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.witness_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.decision_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.event_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client_selected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Event.handle_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client_selected]
