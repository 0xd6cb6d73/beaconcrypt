-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClientLowView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileRefusal
/-! The canonical initial handle client captures the actual pre-Build view while retaining no copy of the hidden bit. Ordinary callbacks, challenge refusals and transcript-parametric reads keep the original initial bookkeeping and complete lower state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret tick)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots last)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- The selected challenge retains its actual pre-call public view and clocks, with no bit field. -/
structure DispatchH (Root : Type) where
  session : Nat
  left : Slice U8
  right : Slice U8
  view : View Root
  roots : Roots Root
  publicBefore : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  apiPosition : Nat
  sourceOrdinal : Nat

/-- Initial metadata surrounds the complete generic lower client and retains no hidden bit. -/
structure StateGI (Root : Type) (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  core : StateG Root source KemSK
  selected : Option (DispatchH Root)
  transcript : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  application : List (Nat × Option Pqxdh.Bytes)
  sourceOrdinal : Nat

/-- The original source dispatch projects its exact opening and roots while forgetting only its bit. -/
noncomputable def dispatchI (held : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Dispatch n source) : DispatchH RatchetChain :=
  ⟨held.session, held.left, held.right, sourceView held.opening, unmap held.roots,
    held.publicBefore, held.apiPosition, held.sourceOrdinal⟩

/-- Every initial field is retained under the exact complete lower-client projection. -/
noncomputable def projI (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) : StateGI RatchetChain source KemSK :=
  ⟨proj1 before.lower, before.selected.map dispatchI, before.transcript, before.application, before.sourceOrdinal⟩

/-- Realization maps only root-valued fields of the captured view and root table. -/
def mapDispatchH {Root : Type} (f : Root → RatchetChain) (held : DispatchH Root) : DispatchH RatchetChain :=
  ⟨held.session, held.left, held.right, mapView f held.view, mapRoots f held.roots,
    held.publicBefore, held.apiPosition, held.sourceOrdinal⟩

/-- The complete initial-state realization preserves all public metadata and disclosure history. -/
def projCI {Root : Type} (f : Root → RatchetChain) (before : StateGI Root source KemSK) : StateGI RatchetChain source KemSK :=
  ⟨projC f before.core, before.selected.map (mapDispatchH f), before.transcript, before.application, before.sourceOrdinal⟩

/-- The empty initial metadata starts with the original empty ledger and disclosure history. -/
def initialClientGI {Root : Type} : StateGI Root source KemSK :=
  ⟨⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩, none, [], [], 0⟩

/-- One original query preserves all initial bookkeeping; an admitted Build captures its actual pre-call view. -/
noncomputable def initialG {Root ObsT : Type} (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) :
    QueryImpl Combined (StateT (StateGI Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)))
  | .inl (.inl query), before => do
      let result ← (lowG lastOf none (.inl query)).run before.core
      pure (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
        { before with
          core := result.2
          sourceOrdinal := before.sourceOrdinal + 1
          transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry.mk (.inl query) (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1)],
          application := before.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply query result.1 })
  | .inl (.inr (.build session left right)), before => do
      if !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then
        let result ← (lowViewG lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))).run before.core
        pure (result.1.1,
          { before with
            core := result.2
            selected := some ⟨session, left, right, result.1.2, before.core.roots,
              before.transcript, before.core.history.position, before.sourceOrdinal⟩,
            sourceOrdinal := before.sourceOrdinal + 1,
            transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right result.1.1] })
      else
        pure (none, { before with
          core := { before.core with history := tick before.core.history }
          transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none] })
  | .inr request, before => do
      let result ← (readT (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) refused request).run before.core
      pure (result.1, { before with core := result.2 })

private theorem ordinary_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id projI <$> (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run before =
      simulateQ (lower created credential policy) ((initialG lastFixed refused bit (.inl (.inl query))).run (projI before)) := by
  have same := low_source created credential policy none (.inl query) before.lower
  have lifted := congrArg (Functor.map (fun (result : Low.Range (.inl query) × StateG RatchetChain source KemSK) => (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
    { projI before with
      core := result.2
      sourceOrdinal := before.sourceOrdinal + 1
      transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry.mk (.inl query) (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1)],
      application := before.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply query result.1 }))) same
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary, initialG, StateT.run, map_bind, map_pure,
    simulateQ_bind, simulateQ_pure, Functor.map_map, bind_assoc, pure_bind, map_eq_pure_bind, Function.comp_def, Prod.map, id_eq, projI] using lifted

set_option backward.isDefEq.respectTransparency false in
/-- T1 and T2a preserve the exact original client under the transcript-parametric stop policy. -/
theorem initial_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool) (query : (Combined).Domain) (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id projI <$> (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy created credential target)
      (some target.2.val) bit query).run before =
      simulateQ (lower created credential (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target))
        ((initialG lastFixed (some target.2.val) bit query).run (projI before)) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      exact ordinary_source created credential _ _ _ ordinary before
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, initialG, StateT.run, projI, Option.isSome_map]
        split
        · have same := lowViewG_source created credential
            (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target) none
            (.inl (.inr (.build session (some (if bit then right else left))))) before.lower
          have lifted := congrArg (Functor.map (fun (result : (Low.Range (.inl (.inr (.build session (some (if bit then right else left))))) × View RatchetChain) × StateG RatchetChain source KemSK) => (result.1.1,
            { projI before with
              core := result.2
              selected := some ⟨session, left, right, result.1.2, (projI before).core.roots,
                before.transcript, before.lower.history.position, before.sourceOrdinal⟩,
              sourceOrdinal := before.sourceOrdinal + 1,
              transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right result.1.1] }))) same
          simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge, StateT.run, map_bind,
            map_pure, simulateQ_bind, simulateQ_pure, Functor.map_map, bind_assoc, pure_bind, map_eq_pure_bind, Function.comp_def, Prod.map, id_eq,
            projI, dispatchI, proj1, Option.map_some] using lifted
        · simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge, map_pure, simulateQ_pure, Prod.map_apply, id_eq, projI, proj1]
  | inr request =>
    have same := readT_source created credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript)
      (some target.2.val) request before.lower
    have lifted := congrArg (Functor.map (fun (result : Option (Secret source KemSK) × StateG RatchetChain source KemSK) => (result.1, { projI before with core := result.2 }))) same
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy, initialG, StateT.run, map_bind, map_pure,
      simulateQ_bind, simulateQ_pure, Functor.map_map, bind_assoc, pure_bind, map_eq_pure_bind, Function.comp_def, Prod.map, id_eq, projI] using lifted


set_option backward.isDefEq.respectTransparency false in
/-- T2b realizes the entire canonical initial state without a new query or a stored hidden bit. -/
theorem initial_natural (f : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle → RatchetChain)
    (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (before : StateGI RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK) :
    simulateQ (tau f) ((initialG lastFixed refused bit query).run (projCI f before)) =
      Prod.map id (projCI f) <$> (initialG last refused bit query).run before := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have same := low_natural f none (.inl ordinary) before.core
      have lifted := congrArg (Functor.map (fun (result : Low.Range (.inl ordinary) × StateG RatchetChain source KemSK) =>
        (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project ordinary result.1,
          { projCI f before with
            core := result.2
            sourceOrdinal := before.sourceOrdinal + 1
            transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry.mk (.inl ordinary) (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project ordinary result.1)]
            application := before.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply ordinary result.1 }))) same
      simpa only [initialG, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure, Functor.map_map,
        map_eq_pure_bind, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projCI] using lifted
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run, projCI, Option.isSome_map]
        split
        · have same := lowViewG_natural f none (.inl (.inr (.build session (some (if bit then right else left))))) before.core
          have lifted := congrArg (Functor.map (fun
            (result : (Low.Range (.inl (.inr (.build session (some (if bit then right else left))))) × View RatchetChain) × StateG RatchetChain source KemSK) =>
            (result.1.1,
              { projCI f before with
                core := result.2
                selected := some ⟨session, left, right, result.1.2, (projCI f before).core.roots,
                  before.transcript, before.core.history.position, before.sourceOrdinal⟩
                sourceOrdinal := before.sourceOrdinal + 1
                transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right result.1.1] }))) same
          simpa only [StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure, Functor.map_map,
            map_eq_pure_bind, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq,
            projCI, projC, mapDispatchH, Option.map_some] using lifted
        · simp only [simulateQ_pure, map_pure, Prod.map, id_eq, projCI, projC]
  | inr request =>
    have same := readT_natural f (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) refused request before.core
    have lifted := congrArg (Functor.map (fun (result : Option (Secret source KemSK) × StateG RatchetChain source KemSK) =>
      (result.1, { projCI f before with core := result.2 }))) same
    simpa only [initialG, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure, Functor.map_map,
      map_eq_pure_bind, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projCI] using lifted

#guard_full_output_values initialG includes [lowViewG, readT]
#guard_full_output_values initial_source includes [lowViewG_source, readT_source]
#guard_full_output_values initial_natural includes [lowViewG_natural, readT_natural]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.DispatchH' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.DispatchH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.StateGI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.StateGI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.dispatchI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.dispatchI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.projI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.projI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.mapDispatchH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.mapDispatchH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.projCI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.projCI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClientGI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClientGI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_natural
