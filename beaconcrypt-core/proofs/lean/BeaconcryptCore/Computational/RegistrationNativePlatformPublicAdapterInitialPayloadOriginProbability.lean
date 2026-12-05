-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound
import BeaconcryptCore.Computational.RegistrationNativePlatformIdentityChangedBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile
/-! A common literal original source sampler retains the full initialized native outcome and platform state before either public origin event is evaluated. It connects the initial-target public changed-prekey exception to the existing original source origin probability. No origin statement is invoked after a KDF game change. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
variable [primitive : AdapterSealPrimitive.Operations]
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (checks : Checks)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (reserveRegistration reservePeer : StateT P ProbComp Bool)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
variable (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
variable (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "Observed" => RegistrationNativeEvents.Observed (RegistrationNativeExperiment.Public × (A × Monitor)) Native
local notation "nativeAdversary" => RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary

noncomputable def common (previous : P) : ProbComp (Option Observed × P) := do
  let initialized ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex serverKeyId
  match initialized with
  | none => pure (none, previous)
  | some initial =>
      (fun result => (some (result.1.1.1, (result.1.1.2, result.1.2)), result.2)) <$>
        ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation initial.created source initial.credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
          (nativeAdversary initial.public) initial.state).run previous)

/-- Evaluating any Boolean event after the common sampler gives the exact original source profile and full platform outcome. -/
theorem observe (event : Observed → Bool) (previous : P) :
    ((RegistrationNativePlatformOrdinaryExperiment.profile (n := n) setup checks wire route representation source ensureInit identityIndex serverKeyId
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P nativeAdversary event).run previous) =
      (fun result => (result.1.any event, result.2)) <$>
        common setup checks route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
          source ensureInit identityIndex serverKeyId bounds bit adversary previous := by
  unfold RegistrationNativePlatformOrdinaryExperiment.profile common
  simp only [StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
  apply bind_congr
  intro initialized
  cases initialized with
  | none =>
    simp only [StateT.run_pure, map_pure]
    rfl
  | some initial =>
    simp only [StateT.run_map, Functor.map_map]
    rfl

local notation "realProfile" => RegistrationNativePlatformOrdinaryExperiment.profile (n := n) setup checks wire route representation source ensureInit identityIndex serverKeyId
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds PqxdhDeploymentInterface.Mode.P nativeAdversary
local notation "badEvent" => fun observed : Observed => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event
  setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.selected (Prod.snd (Prod.snd (Prod.fst observed))))

/-- The public frozen-target exception is bounded by the original real-source changed-prekey event, before any cryptographic game change. -/
theorem public_le_original
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (previous : P) :
    Pr{let result ← ((realProfile badEvent).run previous)}[result.1 = true] ≤
      Pr{let result ← ((realProfile (RegistrationNativeIdentityOriginEvents.event setup.joint canonical)).run previous)}[result.1 = true] := by
  classical
  rw [observe, observe, prEvent_map, prEvent_map]
  apply prEvent_mono_of_support
  intro result supported happened
  unfold common at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, _started, continued⟩ := supported
  cases initialized with
  | none =>
    simp only [mem_support_pure_iff] at continued
    cases continued
    exact False.elim (Bool.false_ne_true happened)
  | some initial =>
    simp only [support_map] at continued
    obtain ⟨actual, reached, same⟩ := continued
    cases same
    change RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) actual.1.1.1.2.2.selected = true at happened
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event, Option.any_eq_true] at happened
    obtain ⟨target, stored, exception⟩ := happened
    have changed := RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap.tagged_changed
      setup checks route representation initial.created initial.credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
        shortRejects bounds bit (adversary initial.public) initial.public initial.state previous actual reached target stored
          (of_decide_eq_true exception)
    change decide (RegistrationNativeIdentityOriginEvents.Changed setup.joint canonical actual.1.1.2.transcript actual.1.2.beacons) = true
    exact decide_eq_true changed

/-- The original public initial-target exception pays the existing executable ordinary joint-identity family, with its generated-index loss retained. -/
theorem public_bound
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (previous : P) (budget : PqxdhDeploymentInterface.Budget)
    (admitted : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (count : Nat) (room : budget.create ≤ count + 1)
    (fallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery) :
    Pr{let result ← ((realProfile badEvent).run previous)}[result.1 = true] ≤
      ∑ target : Fin (count + 1), PqxdhJointIdentity.advantage setup.joint
        (RegistrationNativePlatformIdentityOriginBound.reduction (n := n) setup checks wire route representation view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId bounds .P
          nativeAdversary (fun _ => false) previous count fallback ordinaryFallback target) :=
  le_trans (public_le_original setup checks route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    source ensureInit identityIndex serverKeyId bounds bit adversary shortRejects previous)
    (RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.source_bound setup checks wire route representation view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId bounds bit adversary previous
        budget admitted count room fallback ordinaryFallback)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.observe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_le_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_le_original
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_bound
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability
