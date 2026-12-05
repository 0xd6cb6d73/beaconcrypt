-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBundleLoggedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold
/-! Actual Init publication stages preserve the earlier classical capture while using the original sampled one-time pair, source dictionary and returned object. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

open RegistrationNativePlatformPublicAdapterSourceEvents (Event)
open RegistrationNativePlatformPublicAdapterArchivalCapture (capture)
open RegistrationNativePlatformSdkReification (Backend)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

namespace Generic
variable {T : Type}

omit [FrameDispatchFallback.Operations] in
theorem withKeys (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (control : pqxdh.BeaconFresh) (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair)
    (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log) :
    (fun result => (result.1, fold result.2)) <$>
      RegistrationNativePlatformPublicAdapterBundleLoggedSource.withKeys configuration created Event.stage self control prekey oneTime kem rng before previous prior =
    (fun result => ((AdapterPublicBundlePublication.install self prekey oneTime kem rng result.1.1,
      (result.1.2, result.2)), fold prior)) <$>
      ((simulateQ (RegistrationNativePlatformPublicAdapterBundleLoggedSource.handler configuration created self)
        (RegistrationNativePlatformWriter.begin E control
          ⟨configuration.view.edPublic self.identity_key.public_key, configuration.view.kxPublic prekey.public_key,
            RegistrationNativeBeaconFrontend.pqArray (configuration.view.kemPublic kem.public_key)⟩
          ⟨configuration.view.kxPublic oneTime.public_key⟩ self.authentication.server_pin)).run before).run previous := by
  unfold RegistrationNativePlatformPublicAdapterBundleLoggedSource.withKeys
  rw [RegistrationNativePlatformPublicAdapterBundleStageActual.source]
  have same := congrArg (fun work => work.run previous)
    (RegistrationNativePlatformPublicAdapterArchivalStageFold.neutral
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.handler configuration created self)
      (fun query reply => (RegistrationNativePlatformPublicAdapterBundleStageLog.observation query reply).map Event.stage)
      fold (fun previous query reply => neutral previous _)
      (RegistrationNativePlatformWriter.begin E control
        ⟨configuration.view.edPublic self.identity_key.public_key, configuration.view.kxPublic prekey.public_key,
          RegistrationNativeBeaconFrontend.pqArray (configuration.view.kemPublic kem.public_key)⟩
        ⟨configuration.view.kxPublic oneTime.public_key⟩ self.authentication.server_pin) (before, prior))
  have mapped := congrArg (fun computation => (fun result =>
    ((AdapterPublicBundlePublication.install self prekey oneTime kem rng result.1.1,
      (result.1.2.1, result.2)), result.1.2.2)) <$> computation) same
  simpa only [StateT.run_map, Functor.map_map] using mapped

omit [FrameDispatchFallback.Operations] in
theorem withKeys_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (control : pqxdh.BeaconFresh) (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair)
    (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log)
    (result : (RustM (RegistrationNativePlatformPublicAdapterBundlePhysical.Word R) × (Backend n KemSK × P)) × Log)
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.withKeys configuration created Event.stage self control prekey oneTime kem rng before previous prior)) :
    fold result.2 = fold prior := by
  have law := congrArg (fun work => Prod.snd <$> work)
    (withKeys (fold := fold) (neutral := neutral) configuration created self control prekey oneTime kem rng before previous prior)
  simp only [Functor.map_map] at law
  exact RegistrationNativePlatformPublicAdapterArchivalStageFold.constant_support _ _ _ _ law result supported

omit [FrameDispatchFallback.Operations] in
theorem call_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (self : beaconcrypt_public_wrapper.beacon.Beacon) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log)
    (result : (RustM (RegistrationNativePlatformPublicAdapterBundlePhysical.Word R) × (Backend n KemSK × P)) × Log)
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.call configuration created Event.stage self rng before previous prior)) :
    fold result.2 = fold prior := by
  cases stored : self.state with
  | Fresh control prekey kem =>
    simp only [RegistrationNativePlatformPublicAdapterBundleLoggedSource.call, stored,
      support_bind, Set.mem_iUnion] at supported
    obtain ⟨packet, _, following⟩ := supported
    exact withKeys_preserved (fold := fold) (neutral := neutral) configuration created self control prekey
      ((RegistrationNativePlatformPublicAdapterConfiguration.generation configuration).realize packet.1.1 rng).1 kem
      ((RegistrationNativePlatformPublicAdapterConfiguration.generation configuration).realize packet.1.1 rng).2
      packet.1.2 packet.2 prior result following
  | FreshWithCoins control prekey oneTime kem =>
    simp only [RegistrationNativePlatformPublicAdapterBundleLoggedSource.call, stored] at supported
    exact withKeys_preserved (fold := fold) (neutral := neutral) configuration created self control prekey oneTime kem rng before previous prior result supported
  | InitSent pending prekey oneTime kem | Established control binding manager | Aborted control =>
    simp only [RegistrationNativePlatformPublicAdapterBundleLoggedSource.call, stored,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl

omit [FrameDispatchFallback.Operations] in
theorem operation_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option Pqxdh.Bytes))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index)) :
    fold result.2.2.2 = fold before.backend.2.2 := by
  unfold RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl
  | some self =>
    simp only [selected, support_map, Set.mem_image] at supported
    obtain ⟨packet, reached, same⟩ := supported
    cases same
    change fold packet.2 = fold before.backend.2.2
    rw [← RegistrationNativePlatformPublicAdapterBundleLoggedSource.call_source] at reached
    exact call_preserved (fold := fold) (neutral := neutral) configuration created self before.rng before.backend.1 before.backend.2.1 before.backend.2.2 packet reached

omit [FrameDispatchFallback.Operations] in
theorem operation (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      fold result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index =
    (fun result => (result, fold before.backend.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index) :=
  RegistrationNativePlatformPublicAdapterArchivalStageFold.joint_of_constant _ _ _ _
    (operation_preserved (fold := fold) (neutral := neutral) configuration created before index)

end Generic

omit [FrameDispatchFallback.Operations] in
theorem withKeys (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (control : pqxdh.BeaconFresh) (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair)
    (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log) :
    (fun result => (result.1, capture configuration.view result.2)) <$>
      RegistrationNativePlatformPublicAdapterBundleLoggedSource.withKeys configuration created Event.stage self control prekey oneTime kem rng before previous prior =
    (fun result => ((AdapterPublicBundlePublication.install self prekey oneTime kem rng result.1.1,
      (result.1.2, result.2)), capture configuration.view prior)) <$>
      ((simulateQ (RegistrationNativePlatformPublicAdapterBundleLoggedSource.handler configuration created self)
        (RegistrationNativePlatformWriter.begin E control
          ⟨configuration.view.edPublic self.identity_key.public_key, configuration.view.kxPublic prekey.public_key,
            RegistrationNativeBeaconFrontend.pqArray (configuration.view.kemPublic kem.public_key)⟩
          ⟨configuration.view.kxPublic oneTime.public_key⟩ self.authentication.server_pin)).run before).run previous := by
  exact Generic.withKeys (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    configuration created self control prekey oneTime kem rng before previous prior

omit [FrameDispatchFallback.Operations] in
theorem withKeys_preserved (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (control : pqxdh.BeaconFresh) (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair)
    (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log)
    (result : (RustM (RegistrationNativePlatformPublicAdapterBundlePhysical.Word R) × (Backend n KemSK × P)) × Log)
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.withKeys configuration created Event.stage self control prekey oneTime kem rng before previous prior)) :
    capture configuration.view result.2 = capture configuration.view prior := by
  exact Generic.withKeys_preserved (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    configuration created self control prekey oneTime kem rng before previous prior result supported

omit [FrameDispatchFallback.Operations] in
theorem call_preserved (self : beaconcrypt_public_wrapper.beacon.Beacon) (rng : R)
    (before : Backend n KemSK) (previous : P) (prior : Log)
    (result : (RustM (RegistrationNativePlatformPublicAdapterBundlePhysical.Word R) × (Backend n KemSK × P)) × Log)
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.call configuration created Event.stage self rng before previous prior)) :
    capture configuration.view result.2 = capture configuration.view prior := by
  exact Generic.call_preserved (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    configuration created self rng before previous prior result supported

omit [FrameDispatchFallback.Operations] in
theorem operation_preserved
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option Pqxdh.Bytes))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index)) :
    capture configuration.view result.2.2.2 = capture configuration.view before.backend.2.2 := by
  exact Generic.operation_preserved (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    configuration created before index result supported

omit [FrameDispatchFallback.Operations] in
theorem operation
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      capture configuration.view result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index =
    (fun result => (result, capture configuration.view before.backend.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterBundleLoggedSource.operation configuration created before index) := by
  exact Generic.operation (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    configuration created before index


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.withKeys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.withKeys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.withKeys_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.withKeys_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.call_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.call_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.operation_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.operation_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.withKeys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.withKeys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.withKeys_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.withKeys_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.call_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.call_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.operation_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.operation_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.operation
