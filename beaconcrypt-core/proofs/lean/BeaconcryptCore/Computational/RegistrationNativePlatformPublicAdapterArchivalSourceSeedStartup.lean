-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame
import BeaconcryptCore.Computational.RegistrationNativeServerPinCached
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRouting
/-! Original initialization derives empty bookkeeping and unused roles from the actual constructor, Server ML generation, Server install and pure pin selection. Every reached source cache and sampling outcome is retained. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame (fields nativeFields sampled)
variable {I KemSK Auxiliary Value : Type} {base : OracleSpec I} {n : Nat}
variable {source : RegistrationNativeMldsa.Source}

private theorem pin_fields (_setup : Setup base KemSK) (binding : pqxdh.ServerBinding) (publicKey : Std.Array U8 1952#usize)
    (before : RegistrationWorldServerReplay.Global n Auxiliary)
    (after : RegistrationNativeServerPinRecompute.PinReply × RegistrationWorldServerReplay.Global n Auxiliary)
    (reached : after ∈ support ((RegistrationWorldServerFrontend.initializePin binding publicKey).run before)) :
    fields after.2.2.world.1 = fields before.2.world.1 := by
  rw [RegistrationNativeServerPinRecompute.initialize_native, support_map] at reached
  obtain ⟨returned, actual, same⟩ := reached
  cases same
  rw [RegistrationNativeServerPinRecompute.native_run, mem_support_pure_iff] at actual
  exact congrArg (fun value => fields value.2) actual

private theorem install_fields (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (before : PqxdhRecordLiftWorld.State n) (after : Unit × PqxdhRecordLiftWorld.State n)
    (reached : after ∈ support ((PqxdhRecordLiftWorld.initializeServer created).run before)) :
    fields after.2 = fields before := by
  cases existing : before.server with
  | none =>
    simp only [PqxdhRecordLiftWorld.initializeServer, StateT.run, existing, mem_support_pure_iff] at reached
    cases reached
    rfl
  | some server =>
    simp only [PqxdhRecordLiftWorld.initializeServer, StateT.run, existing, mem_support_pure_iff] at reached
    cases reached
    rfl

/-- Literal Server initialization preserves both bookkeeping fields across pure pin selection. -/
theorem frontend (setup : Setup base KemSK) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (publicKey : Std.Array U8 1952#usize)
    (auxiliary : Auxiliary) (before after : PqxdhRecordLiftWorld.State n)
    (native : RegistrationWorldServerFrontend.State n Auxiliary)
    (reached : (.ok (.Some native), after) ∈ support ((RegistrationWorldServerFrontend.start created publicKey auxiliary).run before)) :
    fields native.global.2.world.1 = fields before := by
  simp only [RegistrationWorldServerFrontend.start, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at reached
  obtain ⟨installed, installedAt, pinned, pinnedAt, returned⟩ := reached
  have inherited := install_fields created before installed installedAt
  have known := pin_fields setup ⟨created.server.server.identity, created.server.server.metadata.sender⟩ publicKey
    (PqxdhJointDhExtractFamily.empty, ⟨auxiliary, [], [], (installed.2, [])⟩) pinned pinnedAt
  cases answered : pinned.1 with
  | fail error | div => simp only [answered] at returned; cases returned
  | ok value => cases value with
    | none => simp only [answered] at returned; cases returned
    | some pin =>
      simp only [answered] at returned
      cases returned
      exact known.trans inherited

/-- Successful original startup has cold bookkeeping and retains its actual source cache. -/
theorem start (setup : Setup base KemSK) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (reached : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    nativeFields initial.state = fields (PqxdhRecordLiftWorld.initial : PqxdhRecordLiftWorld.State n) := by
  simp only [RegistrationNativeExperiment.start, mem_support_bind_iff] at reached
  obtain ⟨constructed, constructedAt, continued⟩ := reached
  have constructedFields := sampled _ (PqxdhRecordLiftWorld.initial : PqxdhRecordLiftWorld.State n) constructed constructedAt
  cases built : constructed.1.1 with
  | none => simp only [built, mem_support_pure_iff] at continued; cases continued
  | some created =>
    simp only [built, mem_support_bind_iff] at continued
    obtain ⟨generated, generatedAt, continued⟩ := continued
    have generatedFields := (sampled _ constructed.2 generated generatedAt).trans constructedFields
    cases chosen : generated.1 with
    | none => simp only [chosen, mem_support_pure_iff] at continued; cases continued
    | some credential =>
      simp only [chosen, mem_support_bind_iff] at continued
      obtain ⟨initialized, initializedAt, returned⟩ := continued
      cases native : initialized.1 with
      | fail error | div => simp only [native, mem_support_pure_iff] at returned; cases returned
      | ok reply => cases reply with
        | none => simp only [native, mem_support_pure_iff] at returned; cases returned
        | some state =>
          simp only [native, mem_support_pure_iff, Option.some.injEq] at returned
          cases returned
          have shape : initialized = (.ok (.Some state), initialized.2) := by rw [← native]
          exact (frontend setup created credential.publicKey RegistrationServerRoleBackend.empty generated.2 initialized.2 state
            (by rw [← shape]; exact initializedAt)).trans generatedFields


/-- Both cold bookkeeping facts follow from the same initialized execution. -/
theorem initialized (setup : Setup base KemSK) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (reached : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    initial.state.server.world.world.1.seeds = PqxdhRecordLiftLazyTable.initial ∧
      ∀ slot role, initial.state.server.world.world.1.used slot role = false := by
  have kept := start setup ensureInit identityIndex serverKeyId initial reached
  exact ⟨congrArg Prod.fst kept, fun slot role => congrFun (congrFun (congrArg Prod.snd kept) slot) role⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.initialized
