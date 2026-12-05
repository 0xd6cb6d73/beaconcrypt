-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClientCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClientNatural
/-! The initial client realizes tagged roots without fixing the read transcript or discarding the pre-Build view. Every equation retains actual callback replies and complete reached client state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (tauG low_realize)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

set_option backward.isDefEq.respectTransparency false in
/-- A read realizes through the same explicit transcript and the unchanged original read continuation. -/
theorem readT_realize {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs)
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) :
    simulateQ (tauG f g) ((readT (ObsT := Obs) transcript refused request).run (projC f before)) =
      Prod.map id (projC f) <$> (readT (ObsT := ObsT) transcript refused request).run before := by
  simp only [readT, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, map_bind, tauG]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, projC]
  | stopped => simp [readK, projC]
  | value reply => simp [readK, projC]
  | kem handle =>
    cases handle with
    | none => simp [readK, projC]
    | some handle =>
      by_cases same : refused = some handle
      · simp [readK, projC, same]
      · simp [readK, projC, same, tauG]

private theorem update_project {Root : Type} (f : Root → RatchetChain) (query : Low.Domain) (reply : Low.Range query)
    (lastValue : Option Root) (tokens : Nat → Option Root) (roots : Roots Root) :
    updateG query reply (lastValue.map f) (fun handle => (tokens handle).map f) (mapRoots f roots) =
      mapRoots f (updateG query reply lastValue tokens roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [updateG, mapRoots, mapInfo, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            same, Option.map_map, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [updateG, finishG, mapRoots, mapInfo, same, Option.map_map, Function.comp_def]
  · rfl

private theorem note_project {Root : Type} (f : Root → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (depth : Option Nat) (entries : Roster) (roots : Roots Root) (snapshots : List (Snapshot Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        (mapRoots f roots) (snapshots.map (mapSnapshot f)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        roots snapshots).map (mapSnapshot f) := by
  cases currentScope with
  | none => rfl
  | some selected =>
    by_cases send : isSend query
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, mapRoots, mapSnapshot]
      rfl
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send]

private theorem after_project {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs)
    (lastOf : ObsT → Option Root) (compat : ∀ obs, lastFixed (g obs) = (lastOf obs).map f)
    (scope : Option Scope) (query : Low.Domain) (reply : Low.Range query) (obs : ObsT)
    (view : View Root) (before : StateG Root source KemSK) :
    afterLowG lastFixed scope query reply (g obs) (mapView f view) (projC f before) =
      projC f (afterLowG lastOf scope query reply obs view before) := by
  simp only [afterLowG, projC, mapView, compat, update_project, note_project]

set_option backward.isDefEq.respectTransparency false in
/-- The admitted challenge retains and realizes the same actual pre-call view and reached state. -/
theorem lowViewG_realize {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs)
    (lastOf : ObsT → Option Root) (compat : ∀ obs, lastFixed (g obs) = (lastOf obs).map f)
    (scope : Option Scope) (query : Low.Domain) (before : StateG Root source KemSK) :
    simulateQ (tauG f g) ((lowViewG lastFixed scope query).run (projC f before)) =
      (fun result => ((result.1.1, mapView f result.1.2), projC f result.2)) <$>
        (lowViewG lastOf scope query).run before := by
  simp only [lowViewG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_pure, map_bind, map_pure, tauG, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [after_project f g lastOf compat]

/-- Forgetting only the retained view recovers the accepted generic low realization law exactly. -/
theorem lowViewG_forget_realize {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs)
    (lastOf : ObsT → Option Root) (compat : ∀ obs, lastFixed (g obs) = (lastOf obs).map f)
    (scope : Option Scope) (query : Low.Domain) (before : StateG Root source KemSK) :
    Prod.map Prod.fst id <$> simulateQ (tauG f g) ((lowViewG lastFixed scope query).run (projC f before)) =
      Prod.map id (projC f) <$> (lowG lastOf scope query).run before := by
  rw [← simulateQ_map, lowG_lowViewG]
  exact low_realize f g lastOf compat scope query before

set_option backward.isDefEq.respectTransparency false in
/-- Every original initial branch realizes the complete no-bit client and actual retained Build view. -/
theorem initial_realize {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs)
    (lastOf : ObsT → Option Root) (compat : ∀ obs, lastFixed (g obs) = (lastOf obs).map f)
    (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : StateGI Root source KemSK) :
    simulateQ (tauG f g) ((initialG lastFixed refused bit query).run (projCI f before)) =
      Prod.map id (projCI f) <$> (initialG lastOf refused bit query).run before := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have same := low_realize f g lastOf compat none (.inl ordinary) before.core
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
        · have same := lowViewG_realize f g lastOf compat none (.inl (.inr (.build session (some (if bit then right else left))))) before.core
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
    have same := readT_realize f g (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) refused request before.core
    have lifted := congrArg (Functor.map (fun (result : Option (Secret source KemSK) × StateG RatchetChain source KemSK) =>
      (result.1, { projCI f before with core := result.2 }))) same
    simpa only [initialG, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure, Functor.map_map,
      map_eq_pure_bind, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projCI] using lifted


#guard_full_output_values lowViewG_forget_realize includes [lowG_lowViewG, low_realize]
#guard_full_output_values initial_realize includes [low_realize, lowViewG_realize, readT_realize]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.readT_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.readT_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.lowViewG_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.lowViewG_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.lowViewG_forget_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.lowViewG_forget_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_realize
