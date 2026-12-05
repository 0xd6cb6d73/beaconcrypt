-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
/-! Retain symbolic birth references with the exact actual Finish and Build table-update rules. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind RootInfo ClientRoots)
variable {n : Nat} {source : RegistrationNativeMldsa.Source}

structure Info (Root : Type) where
  kind : Kind
  root : Root
  session : Option Nat

abbrev Roots (Root : Type) := RecordOwner → Option (Info Root)

def mapInfo {Root : Type} (interpret : Root → RatchetChain) (info : Info Root) : RootInfo :=
  ⟨info.kind, interpret info.root, info.session⟩

def mapRoots {Root : Type} (interpret : Root → RatchetChain) (roots : Roots Root) : ClientRoots :=
  fun owner => (roots owner).map (mapInfo interpret)

/-- The last present root reference follows the original callback order and retains absent replies. -/
def last {Root : Type} (obs : List (Option Root)) : Option Root :=
  obs.foldl (fun previous reply => reply.orElse (fun _ => previous)) none

def toObs {Root : Type} (interpret : Root → RatchetChain) (obs : List (Option Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs :=
  obs.map fun reply => match reply with
    | none => .None
    | some root => .Some (interpret root).bytes

/-- Mapping symbolic replies to their actual bytes preserves the selected last callback, including None. -/
theorem last_source {Root : Type} (interpret : Root → RatchetChain) (obs : List (Option Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed (toObs interpret obs) = (last obs).map interpret := by
  induction obs using List.reverseRecOn with
  | nil => rfl
  | append_singleton prior final ih =>
    cases final <;>
      simp [RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed, toObs, last, List.map_append, List.foldl_append] at ih ⊢
    exact ih

/-- Finish writes the last reached callback reference only on an actual successful reply. -/
noncomputable def finish {Root : Type} (index : Nat) (reply : Option Pqxdh.Bytes) (obs : List (Option Root)) (before : Roots Root) : Roots Root :=
  match reply with
  | none => before
  | some _ => Function.update before (.beacon index) ((last obs).map fun root => ⟨.beacon, root, none⟩)

/-- Build retains the consumed token reference and real session on the actual successful reply. -/
noncomputable def build {Root : Type} (handle : Nat) (reply : Option PqxdhServerRegistrationPublication.Response)
    (token : Option Root) (before : Roots Root) : Roots Root :=
  match reply with
  | none => before
  | some response => Function.update before (.serverPeer response.keyId) (token.map fun root => ⟨.server, root, some handle⟩)

/-- Symbolic Finish table updates restore the literal native update, with no root-byte uniqueness premise. -/
theorem finish_source {Root : Type} (interpret : Root → RatchetChain) (index : Nat) (reply : Option Pqxdh.Bytes)
    (obs : List (Option Root)) (before : Roots Root) :
    mapRoots interpret (finish index reply obs before) =
      RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate index reply (toObs interpret obs) (mapRoots interpret before) := by
  cases reply with
  | none => rfl
  | some response =>
    funext owner
    by_cases same : owner = .beacon index <;>
      simp [mapRoots, finish, RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate, same, last_source, Function.comp_def, mapInfo]

/-- The Build equation uses the actual token projection; its live provenance is proved separately. -/
theorem build_source {Root : Type} (interpret : Root → RatchetChain) (handle : Nat)
    (reply : Option PqxdhServerRegistrationPublication.Response) (token : Option Root)
    (opening : RegistrationNativeKemServerState.State n source) (before : Roots Root)
    (token_source : token.map interpret = RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening handle) :
    mapRoots interpret (build handle reply token before) =
      RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate handle reply opening (mapRoots interpret before) := by
  cases reply with
  | none => rfl
  | some response =>
    funext owner
    by_cases same : owner = .serverPeer response.keyId <;>
      simp [mapRoots, build, RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate, same, ← token_source, Function.comp_def, mapInfo]

/-- The actual low-query constructor determines whether Build, Finish or no table update occurs. -/
noncomputable def update {Root : Type} :
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → List (Option Root) →
    (Nat → Option Root) → Roots Root → Roots Root
  | .inl (.inr (.build handle _)), reply, _, tokens, before => build handle reply (tokens handle) before
  | .inl (.inr (.finish index _)), reply, obs, _, before => finish index reply obs before
  | _, _, _, _, before => before

/-- All actual low-query cases preserve the entire interpreted table when the token roster corresponds. -/
theorem update_source {Root : Type} (interpret : Root → RatchetChain)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Root))
    (tokens : Nat → Option Root) (opening : RegistrationNativeKemServerState.State n source) (before : Roots Root)
    (token_source : ∀ handle, (tokens handle).map interpret = RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening handle) :
    mapRoots interpret (update query reply obs tokens before) =
      RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply (toObs interpret obs) opening (mapRoots interpret before) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · exact build_source interpret _ _ _ opening before (token_source _)
    · exact finish_source interpret _ _ obs before
  · rfl

/-- Only a reached Build query needs the reference for its own consumed token. -/
def TokenRelated {Root : Type} (interpret : Root → RatchetChain)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (tokens : Nat → Option Root)
    (opening : RegistrationNativeKemServerState.State n source) : Prop :=
  match query with
  | .inl (.inr (.build handle _)) => (tokens handle).map interpret = RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening handle
  | _ => True

/-- The same complete low update needs only the token addressed by this actual Build, with no roster-wide premise. -/
theorem update_source_local {Root : Type} (interpret : Root → RatchetChain)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Root))
    (tokens : Nat → Option Root) (opening : RegistrationNativeKemServerState.State n source) (before : Roots Root)
    (token_source : TokenRelated interpret query tokens opening) :
    mapRoots interpret (update query reply obs tokens before) =
      RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply (toObs interpret obs) opening (mapRoots interpret before) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · exact build_source interpret _ _ _ opening before token_source
    · exact finish_source interpret _ _ obs before
  · rfl

#guard_full_output_values update_source_local includes [build_source, finish_source]

#guard_full_output_values update_source includes [build_source, finish_source]

#guard_full_output_values finish_source includes [last_source]
#guard_full_output_values finish excludes [RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.TokenRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.TokenRelated
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source_local
