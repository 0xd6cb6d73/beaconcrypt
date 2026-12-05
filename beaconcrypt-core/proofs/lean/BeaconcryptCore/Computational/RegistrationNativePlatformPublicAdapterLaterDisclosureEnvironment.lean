-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost
/-! Step-independent environment data of the archival later-disclosure middle hop (route A').

The World-external archival environment keeps its own local state `EA`: the entry-valued callback state of the later-disclosure entry layer (actual frontend, local World, owners, parsed-Accept counter, platform, KEM provider, the atom entry cache and the in-flight references), the classical archive captured so far, the actual Server construction record with its 151-byte AD carrier, and the projected startup client. There is no separate entry table: atom entries live in `entry.entries`. The record World coordinate `entry.world.world.1` is held at the placeholder `PqxdhRecordLiftWorld.initial`: the cold startup state `startA` installs the placeholder there (`startA_placed`), no other definition of this module reads or writes it (`revealA_world`, `reserveA_run`), and the environment step of the next work package keeps it there and reaches the shared World only through environment effects. Putting the startup client's record World back into that coordinate gives exactly the cold entry state of the startup client (`startA_restore`).

This module defines only the pieces that do not depend on the environment step: the platform frame reservation lifted to `EA` (`reserveA`), the normalized classical reveal (`revealA`), the first-phase reply (`replyA`), the adaptive post continuation (`continuationA`) and the cold startup state (`startA`). The reveal is the same normalized set the indexed archival template discloses: the classical fields of the startup client, the captured archive, and the classical fields of the terminal client. The terminal client is rendered from the entry state with the all-zero root placeholder; the rendering does not matter, because the classical fields read no root (`revealA_render`). The reveal inventory is unchanged: Server identity seed, Beacon identity, prekey and one-time scalars and the recorded Server ephemeral scalar, and no ML signing credential. All lemmas are definitional projections. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary (coldOf)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec

/-- Local state of the World-external archival environment. -/
structure EA (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  /-- Entry-valued callback state; atom entries are `entry.entries`, the platform is `entry.platform`. -/
  entry : State n mlSource KemSK P
  /-- Classical archive captured at the callback boundaries so far. -/
  archive : Archive
  /-- Actual Server construction record with the 151-byte AD carrier. -/
  created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)
  /-- Projected startup client, whose classical fields open the reveal. -/
  start : RegistrationNativeKemServerState.State n mlSource

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value : Type}

/-- The platform frame reservation acts on the platform coordinate of the entry state and nothing else. -/
def reserveA {E : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (amount : Nat) :
    StateT (EA n mlSource KemSK P) ProbComp (core.result.Result Unit E) := fun e =>
  (fun result => (result.1, { e with entry := { e.entry with platform := result.2 } })) <$>
    (reserveFrame amount).run e.entry.platform

/-- Normalized classical reveal: startup fields, captured archive and terminal fields of the zero-root rendering. -/
noncomputable def revealA (e : EA n mlSource KemSK P) : Reveal :=
  disclose (fields e.created e.start ++ e.archive ++ fields e.created (native zeroRoots e.entry))

/-- The first-phase reply passed to the post client is the successful first-phase value. -/
def replyA (value : Value) (_ : EA n mlSource KemSK P) : RustM Value := .ok value

/-- The adaptive post continuation sees only the first-phase reply and the normalized reveal of the final state. -/
noncomputable def continuationA {Out : Type} (second : RustM Value → Reveal → OracleComp PostSpec Out) :
    Value → EA n mlSource KemSK P → OracleComp PostSpec Out :=
  fun value e => second (replyA value e) (revealA e)

/-- Cold startup state: the cold entry state of the projected startup client with its record World coordinate replaced by the placeholder `PqxdhRecordLiftWorld.initial` (all other coordinates, including the second World coordinate, unchanged), an empty archive, the actual construction record and the projected startup client. -/
def startA (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) : EA n mlSource KemSK P :=
  ⟨{ coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous with
      world := { (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous).world with
        world := (PqxdhRecordLiftWorld.initial,
          (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous).world.world.2) } },
    [], initial.created, RegistrationNativeKemServerState.project initial.state⟩

/-! ## Definitional projections -/

theorem reserveA_run {E : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (amount : Nat)
    (e : EA n mlSource KemSK P) :
    (reserveA reserveFrame amount).run e =
      (fun result => (result.1, { e with entry := { e.entry with platform := result.2 } })) <$>
        (reserveFrame amount).run e.entry.platform := rfl

theorem revealA_unfold (e : EA n mlSource KemSK P) :
    revealA e = disclose (fields e.created e.start ++ e.archive ++ fields e.created (native zeroRoots e.entry)) := rfl

/-- Any root rendering of the terminal entry state gives the same reveal. -/
theorem revealA_render (roots : Roots) (e : EA n mlSource KemSK P) :
    revealA e = disclose (fields e.created e.start ++ e.archive ++ fields e.created (native roots e.entry)) := rfl

theorem replyA_unfold (value : Value) (e : EA n mlSource KemSK P) : replyA value e = .ok value := rfl

theorem continuationA_unfold {Out : Type} (second : RustM Value → Reveal → OracleComp PostSpec Out)
    (value : Value) (e : EA n mlSource KemSK P) :
    continuationA second value e = second (.ok value) (revealA e) := rfl

/-- The startup entry state is the cold entry state of the projected startup client with the record World coordinate at the placeholder. -/
theorem startA_entry (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).entry =
      { coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous with
        world := { (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous).world with
          world := (PqxdhRecordLiftWorld.initial,
            (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous).world.world.2) } } := rfl

/-- The startup state is placed: its record World coordinate is the placeholder. -/
theorem startA_placed (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).entry.world.world.1 = PqxdhRecordLiftWorld.initial := rfl

/-- Writing the startup client's record World back into the placed coordinate gives exactly the cold entry state of the projected startup client. -/
theorem startA_restore (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    { (startA previous initial).entry with
        world := { (startA previous initial).entry.world with
          world := ((RegistrationNativeKemServerState.project initial.state).server.world.world.1,
            (startA previous initial).entry.world.world.2) } } =
      coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous := rfl

theorem startA_archive (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).archive = [] := rfl

theorem startA_created (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).created = initial.created := rfl

theorem startA_start (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).start = RegistrationNativeKemServerState.project initial.state := rfl

/-- The startup local World is the startup client's local World with the record World coordinate at the placeholder and every other coordinate unchanged. -/
theorem startA_world (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).entry.world =
      { (RegistrationNativeKemServerState.project initial.state).server.world with
        world := (PqxdhRecordLiftWorld.initial,
          (RegistrationNativeKemServerState.project initial.state).server.world.world.2) } := rfl

theorem startA_platform (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (startA previous initial).entry.platform = previous := rfl

/-- The reveal reads no coordinate of the local World, in particular not the record World coordinate `entry.world.world.1`. -/
theorem revealA_world (world : RegistrationServerRootCompiler.Local n) (e : EA n mlSource KemSK P) :
    revealA { e with entry := { e.entry with world := world } } = revealA e := rfl

/-- At startup the reveal consists of the startup client's classical fields, read once directly and once through the cold entry state. -/
theorem revealA_startA (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    revealA (startA previous initial) =
      disclose (fields initial.created (RegistrationNativeKemServerState.project initial.state) ++ [] ++
        fields initial.created (RegistrationNativeKemServerState.project initial.state)) := rfl

/-! ## Value guards -/

#guard_full_output_values revealA includes [RegistrationNativePlatformPublicAdapterArchivalCapture.disclose, RegistrationNativePlatformPublicAdapterArchivalKemFields.fields, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots]
#guard_full_output_values revealA excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore]
#guard_full_output_values continuationA includes [revealA, replyA]
#guard_full_output_values startA includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf, RegistrationNativeKemServerState.project, PqxdhRecordLiftWorld.initial]

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.EA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.EA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.replyA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.replyA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.replyA_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.replyA_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_archive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_archive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_created' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_created

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA_platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_startA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA_startA

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment
