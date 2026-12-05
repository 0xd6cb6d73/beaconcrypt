-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility

/-! The root-generic counterpart of the actual initial client keeps its separate transcript, selected opening view, application log and source ordinal. Its read uses the ORIGINAL designationPrefix of the captured initial transcript and returns readK's exact reached core. Native metadata has an explicit forward view, with no inverse or source-success claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT : Type}

/-- The SAME pre-Build metadata, represented by its explicit forward opening view rather than a reconstructed native owner. -/
structure Dispatch (Root : Type) where
  session : Nat
  left : Slice U8
  right : Slice U8
  bit : Bool
  opening : View Root
  roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots Root
  publicBefore : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  apiPosition : Nat
  sourceOrdinal : Nat

/-- Separate initial-client private metadata around the actual generic core. -/
structure State (Root : Type) (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  lower : StateG Root source KemSK
  selected : Option (Dispatch Root)
  transcript : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  application : List (Nat × Option Pqxdh.Bytes)
  sourceOrdinal : Nat

/-- The literal initially empty client, with no selected dispatch or extra root draw. -/
def initial : State Root source KemSK :=
  ⟨⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩, none, [], [], 0⟩

/-- Forward projection of the SAME saved native opening and pre-call roots/public receipts. -/
noncomputable def dispatchView (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Dispatch n source) : Dispatch RatchetChain :=
  ⟨before.session, before.left, before.right, before.bit, sourceView before.opening, unmap before.roots,
    before.publicBefore, before.apiPosition, before.sourceOrdinal⟩

/-- Forward projection of the complete original initial client metadata, retaining all observed coordinates. -/
noncomputable def nativeView (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) : State RatchetChain source KemSK :=
  ⟨proj1 before.lower, before.selected.map dispatchView, before.transcript, before.application, before.sourceOrdinal⟩

/-- The native initial metadata projects exactly to the generic initial state. -/
theorem initial_view : nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
    (n := n) (source := source) (KemSK := KemSK)) = initial := rfl

/-- After the ONE actual selected Build, preserve its pre-call opening view/roots/transcript/positions and actual returned lower core. -/
noncomputable def afterSelected (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : View Root) (before : State Root source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response) (observed : ObsT) : State Root source KemSK :=
  { before with
    lower := afterLowG lastOf none (.inl (.inr (.build session (some (if bit then right else left))))) reply observed opening before.lower
    selected := some ⟨session, left, right, bit, opening, before.lower.roots, before.transcript,
      before.lower.history.position, before.sourceOrdinal⟩
    sourceOrdinal := before.sourceOrdinal + 1 }

/-- The original one-getter/one-selected-Build query order with the SAME parsed opening. -/
noncomputable def selectedBuild (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT (State Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      (Option PqxdhServerRegistrationPublication.Response) := fun before => do
  let opening ← (VSpec Root ObsT source KemSK).query .view
  let called ← (VSpec Root ObsT source KemSK).query (.low opening.parsed
    (.inl (.inr (.build session (some (if bit then right else left))))))
  pure (called.1, afterSelected lastOf bit session left right opening before called.1 called.2)

/-- Every original ordinary public receipt and private application result is retained. -/
def afterOrdinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (before : State Root source KemSK) : State Root source KemSK :=
  { before with
    transcript := before.transcript ++ [⟨.inl query, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual⟩]
    application := before.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply query actual }

/-- ONE actual ordinary callback, original private-application projection and source ordinal increment. -/
noncomputable def ordinary (lastOf : ObsT → Option Root)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) :
    StateT (State Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query) := fun before => do
  let result ← (lowG lastOf none (.inl query)).run before.lower
  pure (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
    afterOrdinary query result.1 { before with lower := result.2, sourceOrdinal := before.sourceOrdinal + 1 })

/-- The original two-alternative receipt is appended after the actual callback. -/
def afterChallenge (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response) (before : State Root source KemSK) : State Root source KemSK :=
  { before with transcript := before.transcript ++
    [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply] }

/-- A refused challenge keeps its selected metadata/source ordinal and performs the original API tick. -/
def refuseChallenge (session : Nat) (left right : Slice U8) (before : State Root source KemSK) : State Root source KemSK :=
  afterChallenge session left right none { before with lower :=
    { before.lower with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.tick before.lower.history } }

/-- Original one-selected-dispatch/equal-nonempty alternatives admission, with every refusal/returned outcome. -/
noncomputable def challenge (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT (State Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      (Option PqxdhServerRegistrationPublication.Response) := fun before =>
  if !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then do
    let result ← (selectedBuild lastOf bit session left right).run before
    pure (result.1, afterChallenge session left right result.1 result.2)
  else pure (none, refuseChallenge session left right before)

/-- Capture the ORIGINAL initial transcript's designationPrefix; commit readK's SAME returned core and retain every other private field. -/
noncomputable def read (refused : Option Nat) (request : Request) :
    StateT (State Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)) (Option (Secret source KemSK)) := fun before => do
  let reply ← (VSpec Root ObsT source KemSK).query (.read
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
  let result ← readK refused request before.lower reply
  pure (result.1, { before with lower := result.2 })

/-- The complete actual initial ordinary/challenge/read interface, distinct from record ledgerG and the sealing backend. -/
noncomputable def initialG (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
      (StateT (State Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)))
  | .inl (.inl query) => ordinary lastOf query
  | .inl (.inr (.build session left right)) => challenge lastOf bit session left right
  | .inr request => read refused request

/-- Exact returned-core equality in the actual initial read continuation, including every optional/policy/stopped/KEM result. Other initial metadata is unchanged. -/
theorem read_core (before : State Root source KemSK) (after : Option (Secret source KemSK) × StateG Root source KemSK)
    (result : Option (Secret source KemSK) × State Root source KemSK)
    (returned : result ∈ support (pure (after.1, { before with lower := after.2 }) : OracleComp (VSpec Root ObsT source KemSK) _)) :
    result.2.lower = after.2 := by
  have same := eq_of_mem_support_pure _ returned
  subst result
  rfl

/-- The original ordinary receipt/application update commutes with the explicit native metadata projection. -/
theorem ordinary_receipt_view (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary query actual before) =
      afterOrdinary query actual (nativeView before) := rfl

/-- The original challenge receipt is retained by that same forward metadata projection. -/
theorem challenge_receipt_view (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge session left right reply before) =
      afterChallenge session left right reply (nativeView before) := rfl

/-- The original refused challenge keeps selected/source metadata and its actual API tick under the projection. -/
theorem refused_view (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge session left right before) =
      refuseChallenge session left right (nativeView before) := rfl

/-- Exact selected metadata uses the SAME pre-call opening/roots/transcript/positions. This statement does not assert a source law for the separate changing lower callback. -/
theorem selected_metadata_view (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected bit session left right opening before reply observed)).selected =
      (afterSelected RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right
        (sourceView opening) (nativeView before) reply observed).selected := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Dispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.dispatchView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.dispatchView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterSelected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterSelected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selectedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selectedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterOrdinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterOrdinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterChallenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refuseChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refuseChallenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initialG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initialG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_receipt_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_receipt_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_receipt_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_receipt_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refused_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refused_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_metadata_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_metadata_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial includes [
  BeaconcryptCore.Computational.RegistrationNativeLedger.empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.dispatchView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.sourceView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.unmap]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.proj1,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.dispatchView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterSelected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selectedBuild includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterSelected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterOrdinary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterOrdinary]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterChallenge includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refuseChallenge includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.afterChallenge,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.tick]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selectedBuild,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refuseChallenge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initialG includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_core includes [
  OracleComp.eq_of_mem_support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_receipt_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_receipt_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.refused_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_metadata_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.nativeView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected]
