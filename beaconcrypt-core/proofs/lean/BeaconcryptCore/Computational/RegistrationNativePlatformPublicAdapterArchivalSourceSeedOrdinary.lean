-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler
import BeaconcryptCore.Computational.RegistrationNativeG3AuditWorldFrame

/-! Actual dynamic ordinary source record callbacks preserve the entire hidden seed table and all used-role bits. The runtime writer, original platform state and every refusal are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeG3KnownWorldFrameCore (Allowed)
variable {n : Nat} {I KemSK Reader Response P E A : Type} {base : OracleSpec I}

def fields (before : PqxdhRecordLiftWorld.State n) := (before.seeds,before.used)
def clientFields {source : RegistrationNativeMldsa.Source} (before : RegistrationNativeKemServerState.State n source) := fields before.server.world.world.1

private theorem bind_apply {S X Y : Type} {M : Type → Type} [Monad M]
    (work : StateT S M X) (next : X → StateT S M Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem lift_apply {S X : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (work : M X) (before : S) :
    (StateT.lift work : StateT S M X) before = (fun result => (result,before)) <$> work := bind_pure_comp _ _
private theorem pure_apply {S X : Type} {M : Type → Type} [Monad M] (value : X) (before : S) :
    (pure value : StateT S M X) before = pure (value,before) := rfl

private theorem server (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : PqxdhRecordLiftWorld.State n) (previous : P)
    (result : RawCtxServerMixed.SourceSpec.Range query × PqxdhRecordLiftWorld.State n) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous)) :
    fields result.2 = fields before := by
  cases present : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, present, pure_apply, mem_support_pure_iff] at supported
    all_goals cases supported; rfl
  | some current =>
    simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, present,
      bind_apply, pure_apply, bind_pure_comp, support_map] at supported
    obtain ⟨inner,_reached,same⟩ := supported
    cases same
    rfl

private theorem beacon (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftWorld.State n) (previous : P)
    (result : RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftWorld.State n) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous)) :
    fields result.2 = fields before := by
  cases present : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, present, pure_apply, mem_support_pure_iff] at supported
    cases supported
    rfl
  | some current =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, present,
      bind_apply, pure_apply, bind_pure_comp, support_map] at supported
    obtain ⟨inner,_reached,same⟩ := supported
    cases same
    rfl

/-- Source World routing preserves seeds and role-use bits whenever its literal query does not install a hidden kernel. -/
theorem handler (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) (allowed : Allowed query)
    (before : PqxdhRecordLiftWorld.State n) (previous : P)
    (result : (PqxdhRecordLiftInterface.WorldSpec n).Range query × PqxdhRecordLiftWorld.State n) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route query).run before).run previous)) :
    fields result.2 = fields before := by
  rcases query with created | query | query
  · simp only [RegistrationNativePlatformOrdinaryWorld.handler, RegistrationNativePlatformOrdinaryWorld.liftWorld,
      StateT.run, lift_apply, support_map] at supported
    obtain ⟨inner,reached,same⟩ := supported
    cases same
    have kept := RegistrationNativeG3AuditWorldFrame.keeps setup codec route (.inl created) trivial before result reached
    exact Prod.ext kept.1 kept.2
  · simp only [RegistrationNativePlatformOrdinaryWorld.handler, RegistrationNativePlatformOrdinaryWorld.liftWorld,
      StateT.run, lift_apply, support_map] at supported
    obtain ⟨inner,reached,same⟩ := supported
    cases same
    have kept := RegistrationNativeG3AuditWorldFrame.keeps setup codec route (.inr (.inl query)) allowed before result reached
    exact Prod.ext kept.1 kept.2
  · rcases query with (query | query) | ⟨owner, (plaintext | raw)⟩
    · exact server setup codec reserve route (.inl query) before previous result next supported
    · exact server setup codec reserve route (.inr query) before previous result next supported
    · exact beacon setup codec reserve owner (.inl plaintext) before previous result next supported
    · exact beacon setup codec reserve owner (.inr raw) before previous result next supported

/-- The original CBOR gate preserves the same seed/use fields both when it refuses and when it executes the source callback. -/
theorem guarded (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) (allowed : Allowed query)
    (before : PqxdhRecordLiftWorld.State n) (previous : P)
    (result : (PqxdhRecordLiftInterface.WorldSpec n).Range query × PqxdhRecordLiftWorld.State n) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route query).run before).run previous)) :
    fields result.2 = fields before := by
  cases refused : CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | some reply =>
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, refused, pure_apply, mem_support_pure_iff] at supported
    cases supported
    rfl
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, refused] at supported
    exact handler setup codec reserve route query allowed before previous result next supported

private theorem map_apply {S X Y : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem world {source : RegistrationNativeMldsa.Source}
    (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (safe : ∀ initial previous (answer : A × PqxdhRecordLiftWorld.State n) next,
      (answer,next) ∈ support ((work.run initial).run previous) → fields answer.2 = fields initial)
    (before : RegistrationNativeKemServerState.State n source) (previous : P)
    (result : A × RegistrationNativeKemServerState.State n source) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryKemHandler.world work).run before).run previous)) :
    clientFields result.2 = clientFields before := by
  simp only [RegistrationNativePlatformOrdinaryKemHandler.world, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  cases same
  exact safe _ _ _ _ called

/-- Every actual ongoing source send/raw callback preserves the complete seed/use fields; the query type itself excludes hidden installation. -/
theorem record {source : RegistrationNativeMldsa.Source} (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : RegistrationNativeKemServerState.State n source) (previous : P)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × RegistrationNativeKemServerState.State n source) (next : P)
    (supported : (result,next) ∈ support (((RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserve route query).run before).run previous)) :
    clientFields result.2 = clientFields before := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformOrdinaryKemHandler.record] at supported
    exact world _ (guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
      (.inr (.inr (.inl query))) trivial) before previous result next supported
  | inr query =>
    rcases query with ⟨owner, (plaintext | raw)⟩
    · cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found, pure_apply, mem_support_pure_iff] at supported
        cases supported
        rfl
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found] at supported
        exact world _ (guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
          (.inr (.inr (.inr (selected.worldOwner,.inl plaintext)))) trivial) before previous result next supported
    · cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found, pure_apply, mem_support_pure_iff] at supported
        cases supported
        rfl
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found] at supported
        exact world _ (guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
          (.inr (.inr (.inr (selected.worldOwner,.inr raw)))) trivial) before previous result next supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.guarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.record
