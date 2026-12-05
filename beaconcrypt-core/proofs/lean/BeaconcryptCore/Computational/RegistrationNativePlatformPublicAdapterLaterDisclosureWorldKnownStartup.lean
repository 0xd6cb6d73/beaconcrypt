-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwners

/-! Actual native startup establishes the cold Server/Beacon state needed by the archival shared-World comparison. The proof follows construction, local ML generation and private Server installation on their supported branches, retaining the reached World rather than resetting it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK Auxiliary α ι : Type} {base : OracleSpec ι}

/-- The private one-time Server installation keeps every other World coordinate. -/
noncomputable def installWorld (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (world : PqxdhRecordLiftWorld.State n) : PqxdhRecordLiftWorld.State n :=
  match world.server with
  | some _ => world
  | none => {world with server := some (PqxdhRecordLiftWorld.importedServer created)}

/-- The exact pure native frontend startup retains its configured pin, empty sessions and auxiliary state. -/
theorem frontend_start (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (publicKey : Std.Array U8 1952#usize) (auxiliary : Auxiliary) (world : PqxdhRecordLiftWorld.State n) :
    (RegistrationWorldServerFrontend.start created publicKey auxiliary).run world =
      pure (.ok (.Some (⟨created, created.control,
        ⟨⟨created.server.server.identity, created.server.server.metadata.sender⟩, publicKey⟩,
        created.consumed, [],
        (PqxdhJointDhExtractFamily.empty, ⟨auxiliary, [], [], (installWorld created world, [])⟩)⟩ :
          RegistrationWorldServerFrontend.State n Auxiliary)), installWorld created world) := by
  cases found : world.server <;>
    simp only [RegistrationWorldServerFrontend.start, PqxdhRecordLiftWorld.initializeServer, installWorld,
      StateT.run, found, pure_bind] <;> rfl

private theorem sampled_owners (work : ProbComp α) (world : PqxdhRecordLiftWorld.State n)
    (result : α × PqxdhRecordLiftWorld.State n)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run world)) :
    result.2.owners = world.owners := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, _called, rfl⟩ := reached
  rfl

/-- Every supported successful original startup derives its empty Beacon/session rosters, empty role backend and empty World owners. -/
theorem start_fields (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    initial.state.beacons = [] ∧ initial.state.parsedAccepts = 0 ∧ initial.state.server.sessions = [] ∧
      initial.state.server.world.auxiliary = RegistrationServerRoleBackend.empty ∧
      initial.state.server.world.world.1.owners = [] := by
  simp only [RegistrationNativeExperiment.start, mem_support_bind_iff] at supported
  obtain ⟨constructed, constructorSupport, continued⟩ := supported
  have constructorOwners := sampled_owners _ _ constructed constructorSupport
  cases constructor : constructed.1.1 with
  | none => simp only [constructor, mem_support_pure_iff, reduceCtorEq] at continued
  | some created =>
    simp only [constructor, mem_support_bind_iff] at continued
    obtain ⟨generated, generationSupport, continued⟩ := continued
    have generationOwners := sampled_owners _ _ generated generationSupport
    cases generation : generated.1 with
    | none => simp only [generation, mem_support_pure_iff, reduceCtorEq] at continued
    | some credential =>
      simp only [generation] at continued
      rw [frontend_start] at continued
      simp only [pure_bind, mem_support_pure_iff, Option.some.injEq] at continued
      cases continued
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      change (installWorld created generated.2).owners = []
      cases found : generated.2.server <;>
        simpa only [installWorld, found, PqxdhRecordLiftWorld.initial] using generationOwners.trans constructorOwners

/-- The actual source startup exposes no Server ephemeral scalar in the archival reveal inventory. -/
theorem ephemeral_start (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.project initial.state) = [] := by
  have fields := start_fields setup source ensureInit identityIndex serverKeyId initial supported
  change RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral
    (⟨initial.state.server.world.auxiliary, _, _⟩ : RegistrationNativePlatformSdkReification.Backend n Unit) = []
  rw [fields.2.2.2.1]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.installWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.installWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ephemeral_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ephemeral_start
