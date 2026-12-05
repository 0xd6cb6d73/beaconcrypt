-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsRecords
import BeaconcryptCore.Computational.RegistrationNativePrimitiveCosts
/-! The actual archival World startup has its literal constructor and Server ML generation coin costs. Installation and stored-pin selection are pure local work, and startup makes no shared hash or administrative capability request. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (WorldSpec EffectKind coinLift)
open PqxdhRecordLiftBudget (WorldEffect)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (startW)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}

private theorem source_start_uniform
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (publicKey : Std.Array U8 1952#usize) (auxiliary : Auxiliary) (world : PqxdhRecordLiftWorld.State n) :
    ((RegistrationWorldServerFrontend.start created publicKey auxiliary).run world).IsTotalQueryBound 0 := by
  simp only [RegistrationWorldServerFrontend.start, PqxdhRecordLiftWorld.initializeServer, StateT.run]
  cases world.server <;> simp only [RegistrationWorldServerFrontend.initializePin, pure_bind] <;> trivial

/-- The actual World startup charges only its original initialization, identity and Server ML generation samplers; hash and administrative counts are zero. -/
theorem startup_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (qInit qGenerate : Nat) (initialization : (ensureInit.run ()).IsTotalQueryBound qInit)
    (generation : source.generate.IsTotalQueryBound qGenerate) (kind : EffectKind) :
    (startW (n := n) setup source ensureInit identityIndex serverKeyId).IsQueryBoundP (WorldEffect kind)
      (if kind = .coin then qInit + 32 + qGenerate else 0) := by
  have constructor151 :
      ((PqxdhLiveServerConstruction.construct (P := Std.Array U8 151#usize) setup.joint ensureInit
        identityIndex serverKeyId none).run ()).IsTotalQueryBound (qInit + 32) := by
    simpa only [Option.isNone_none, ite_true] using
      PqxdhLiveServerConstruction.construct_uniform (P := Std.Array U8 151#usize) setup.joint ensureInit qInit
        (fun state => by cases state; exact initialization) identityIndex serverKeyId none ()
  have join : (if kind = .coin then qInit + 32 else 0) + (if kind = .coin then qGenerate else 0) =
      (if kind = .coin then qInit + 32 + qGenerate else 0) := by cases kind <;> rfl
  rw [← join]
  unfold startW
  apply isQueryBoundP_bind (RegistrationNativeSelectiveRecordStartup.coins_effect kind _ (qInit + 32) constructor151)
  rintro ⟨_ | created, _⟩ _
  · trivial
  · rw [← Nat.add_zero (if kind = .coin then qGenerate else 0)]
    apply isQueryBoundP_bind (RegistrationNativeSelectiveRecordStartup.coins_effect kind _ qGenerate
      (RegistrationNativePrimitiveCosts.generation_bound source qGenerate generation))
    rintro (_ | credential) _
    · trivial
    · apply isQueryBoundP_bind (n := 0) (m := 0)
      · simp [WorldEffect]
      · intro _ _
        apply isQueryBoundP_bind (n := 0) (m := 0)
          (by simpa only [ite_self] using
            (RegistrationNativeSelectiveRecordStartup.coins_effect kind _ 0
              (source_start_uniform created credential.publicKey RegistrationServerRoleBackend.empty
                RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeholder)))
        intro initialized _
        split <;> trivial

/-- The initialized archival endpoint needs only its original Server ML generation bound; its constructor contributes the existing32 identity bytes. -/
theorem startup_effect_initialized (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (identityIndex : Nat) (serverKeyId : U64) (qGenerate : Nat)
    (generation : source.generate.IsTotalQueryBound qGenerate) (kind : EffectKind) :
    (startW (n := n) setup source (pure true) identityIndex serverKeyId).IsQueryBoundP (WorldEffect kind)
      (if kind = .coin then 32 + qGenerate else 0) := by
  simpa only [Nat.zero_add] using
    (startup_effect (n := n) setup source (pure true) identityIndex serverKeyId 0 qGenerate (by trivial) generation kind)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_effect_initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_effect_initialized
