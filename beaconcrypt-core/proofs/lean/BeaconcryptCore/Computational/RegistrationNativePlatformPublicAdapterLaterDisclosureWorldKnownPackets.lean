-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownScope
/-! Successful startup packets retain the exact reached World through the existing coin projection. Failed startup contributes no packet; its final event is the chosen false continuation. No World is reconstructed from a failed Native.start result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationWorldCoinCompiler (eraseCoin)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (startW placeServer)
variable {n : Nat} {KemSK A I Reader Response : Type} {source : RegistrationNativeMldsa.Source} {base : OracleSpec I}

/-- Placing the existing record World at the environment placeholder keeps every other startup field. -/
def eraseInitial (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    RegistrationNativeExperiment.Initial n KemSK source :=
  { initial with state := { initial.state with server := placeServer initial.state.server } }

/-- Original native startup contributes its actual reached World only on successful branches. -/
def nativePacket (initial : Option (RegistrationNativeExperiment.Initial n KemSK source)) :
    Option (RegistrationNativeExperiment.Initial n KemSK source × PqxdhRecordLiftWorld.State n) :=
  initial.map fun current => (eraseInitial current, eraseCoin current.state.server.world.world.1)

/-- World startup contributes exactly its successful environment initial state and reached projected World. -/
def worldPacket (result : Option (RegistrationNativeExperiment.Initial n KemSK source) × PqxdhRecordLiftWorld.State n) :
    Option (RegistrationNativeExperiment.Initial n KemSK source × PqxdhRecordLiftWorld.State n) :=
  result.1.map fun current => (current, eraseCoin result.2)

/-- Reapplying the existing coin-effect projection keeps every other actual World field. -/
theorem eraseCoin_idempotent (world : PqxdhRecordLiftWorld.State n) : eraseCoin (eraseCoin world) = eraseCoin world := by
  simp only [eraseCoin, Function.update_idem]

/-- A pure local frontend computation contributes no native sampler draw and retains the entire actual World. -/
theorem sampled_pure (value : A) (world : PqxdhRecordLiftWorld.State n) :
    (PqxdhRecordLiftWorld.sampled (pure value : ProbComp A)).run world = pure (value, world) := by
  simpa only [simulateQ_pure, StateT.run_pure] using
    (RegistrationWorldCoinCompiler.native_program (pure value : ProbComp A) world).symm

/-- The proof-local interpretation keeps the literal private Server installation. -/
theorem native_startup_install (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (world : PqxdhRecordLiftWorld.State n) :
    (nativeStartup setup codec route (.inl created)).run world = pure ((), installWorld created world) := by
  change (PqxdhRecordLiftWorld.initializeServer created).run world = _
  cases found : world.server <;> simp only [PqxdhRecordLiftWorld.initializeServer, installWorld, StateT.run, found]

/-- After failure is discarded, native sampled interpretation of the actual startup AST is exactly the original native startup packet. -/
theorem native_start_packets (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) :
    worldPacket <$> (simulateQ (nativeStartup setup codec route)
      (startW (n := n) setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial =
      nativePacket <$> RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId := by
  unfold startW RegistrationNativeExperiment.start
  simp only [simulateQ_bind, StateT.run_bind, map_bind, native_startup_coins]
  apply bind_congr
  rintro ⟨⟨_ | created, previous⟩, world⟩
  · simp only [simulateQ_pure, StateT.run_pure, map_pure, worldPacket, nativePacket, Option.map_none]
  · simp only [simulateQ_bind, StateT.run_bind, map_bind, native_startup_coins]
    apply bind_congr
    rintro ⟨_ | credential, reached⟩
    · simp only [simulateQ_pure, StateT.run_pure, map_pure, worldPacket, nativePacket, Option.map_none]
    · dsimp only
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind,
        native_startup_install, pure_bind, frontend_start]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure,
        map_pure, worldPacket, nativePacket, Option.map_some, eraseInitial, placeServer]
      rfl

/-- Actual startup packets agree exactly after retaining successful reached Worlds and discarding only failed-branch World observations. -/
theorem start_packets (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) :
    worldPacket <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (startW (n := n) setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial =
      nativePacket <$> RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId := by
  have projected := congrArg (fun computation : ProbComp
      (Option (RegistrationNativeExperiment.Initial n KemSK source) × PqxdhRecordLiftWorld.State n) => worldPacket <$> computation)
    (startup_erased (n := n) setup codec route source ensureInit identityIndex serverKeyId)
  have normalized : worldPacket <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (startW (n := n) setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial =
      worldPacket <$> (simulateQ (nativeStartup setup codec route)
        (startW setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial := by
    have collapse : (fun result : Option (RegistrationNativeExperiment.Initial n KemSK source) × PqxdhRecordLiftWorld.State n =>
        worldPacket (Prod.map id eraseCoin result)) = worldPacket := by
      funext result
      simp only [worldPacket, Prod.map, id_eq, eraseCoin_idempotent]
    rw [Functor.map_map, collapse] at projected
    exact projected
  exact normalized.trans (native_start_packets setup codec route source ensureInit identityIndex serverKeyId)

/-- The chosen final-event continuation: startup refusal is exactly false, without an invented failed-start World. -/
def startupAfter (after : RegistrationNativeExperiment.Initial n KemSK source → PqxdhRecordLiftWorld.State n → ProbComp Bool) :
    Option (RegistrationNativeExperiment.Initial n KemSK source × PqxdhRecordLiftWorld.State n) → ProbComp Bool
  | none => pure false
  | some (initial, world) => after initial world

/-- The repaired startup comparison is after the actual failure-false continuation and keeps the exact successful reached World. -/
theorem start_commute (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64)
    (after : RegistrationNativeExperiment.Initial n KemSK source → PqxdhRecordLiftWorld.State n → ProbComp Bool) :
    (do
      let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId
      match initial with
      | none => pure false
      | some initial => after (eraseInitial initial) (eraseCoin initial.state.server.world.world.1)) =
    (do
      let reached ← (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
        (startW setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial
      match reached.1 with
      | none => pure false
      | some initial => after initial (eraseCoin reached.2)) := by
  have combined := congrArg (fun computation => computation >>= startupAfter after)
    (start_packets (n := n) setup codec route source ensureInit identityIndex serverKeyId).symm
  simp only [bind_map_left] at combined
  convert combined using 1
  · apply bind_congr
    intro initial
    cases initial <;> rfl
  · apply bind_congr
    rintro ⟨initial, world⟩
    cases initial <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativePacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativePacket

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.worldPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.worldPacket

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_idempotent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sampled_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sampled_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_start_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_start_packets

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_startup_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_startup_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_packets

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startupAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startupAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_commute
