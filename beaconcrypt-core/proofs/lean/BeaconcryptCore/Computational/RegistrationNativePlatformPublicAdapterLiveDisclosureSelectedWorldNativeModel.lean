-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
/-! The native World comparison changes only its private full-response lookup. Its complete stored-AD routes, current Beacon controller, attempted-frame log, persistent seed table, capability effects and dynamic writer remain the original operations. The production specialization is the literal existing KnownWorld handler. This is comparison state, not driver-readable selected material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel
open PqxdhJointKdfGame RawCtxSelectedParentTable
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State M produce)
open PqxdhRecordLiftInterface PqxdhServerAuthExperiment
variable {n : Nat} {P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

noncomputable def serverStep (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : M n P (RawCtxServerMixed.SourceSpec.Range query) := fun before =>
  match before.server with
  | none => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, before)
  | some server => do
      let result ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile source reserve prior)
        (PqxdhDeploymentNative.logged
          ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => server.sender) route read query).run server.records))
      pure (result.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2
        { before with server := some { server with records := result.1.2 } })

noncomputable def beaconStep (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (read : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    M n P (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, before)
  | some phase => do
      let result ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile source reserve prior)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run ⟨phase, before.ownerRaw owner⟩))
      pure (result.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2
        { before with owners := before.owners.set owner result.1.2.phase, ownerRaw := Function.update before.ownerRaw owner result.1.2.rawAttempts })

noncomputable def handler (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (WorldSpec n) (M n P)
  | .inl created => RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld created
  | .inr (.inl query) => RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query)
  | .inr (.inr (.inl (.inl input))) => serverStep source reserve prior route read (.inl input)
  | .inr (.inr (.inl (.inr raw))) => serverStep source reserve prior route read (.inr raw)
  | .inr (.inr (.inr (owner, .inl plaintext))) => beaconStep source reserve prior read owner (.inl plaintext)
  | .inr (.inr (.inr (owner, .inr raw))) => beaconStep source reserve prior read owner (.inr raw)

noncomputable def guarded (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (WorldSpec n) (M n P) := fun query before =>
  match CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell before) with
  | some reply => pure (reply, before)
  | none => (handler source reserve prior route read query).run before


/-- Production lookup restores the literal existing current stored-AD Server compiler, including its exact dynamic writer and attempted-frame publication. -/
theorem server_production (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) :
    serverStep (n := n) setup.source reserve (PqxdhJointKdf.productionStream setup.source.crypto) route codec.frameRead query =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep setup codec reserve route query := by
  funext before
  simp only [serverStep, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.production]
  cases query <;> rfl

/-- Production lookup restores the literal existing current Beacon compiler with the same native shell, raw counts and full writer log. -/
theorem beacon_production (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    beaconStep (n := n) setup.source reserve (PqxdhJointKdf.productionStream setup.source.crypto) codec.frameRead owner query =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep setup codec reserve owner query := by
  funext before
  simp only [beaconStep, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.production]
  cases query <;> rfl

/-- The production comparison World is the exact original initialized-capability/record handler, not a caller-supplied whole-program correspondence. -/
theorem production (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    handler (n := n) setup.source reserve (PqxdhJointKdf.productionStream setup.source.crypto) route codec.frameRead =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler setup codec reserve route := by
  funext query
  rcases query with created | (effect | (query | ⟨owner, query⟩))
  · rfl
  · rfl
  · cases query with
    | inl input => exact server_production setup codec reserve route (.inl input)
    | inr raw => exact server_production setup codec reserve route (.inr raw)
  · cases query with
    | inl plaintext => exact beacon_production setup codec reserve owner (.inl plaintext)
    | inr raw => exact beacon_production setup codec reserve owner (.inr raw)

/-- The production comparison retains the original complete World handler and its exact public CBOR/refusal gate. -/
theorem guarded_production (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    guarded (n := n) setup.source reserve (PqxdhJointKdf.productionStream setup.source.crypto) route codec.frameRead =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route := by
  funext query before
  rw [guarded, production]
  rfl


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.server_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.server_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.beacon_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.beacon_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded_production
