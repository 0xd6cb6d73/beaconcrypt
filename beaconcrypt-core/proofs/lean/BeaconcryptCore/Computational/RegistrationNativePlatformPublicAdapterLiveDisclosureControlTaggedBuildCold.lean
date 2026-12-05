-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
/-! A literal caller-RNG cold constructor and the actual complete four-callback registration path reach a real installed peer. All startup seeds, source hashes, agreement samples and dynamic writer state remain in the original interpretation. This is registration liveness only; it does not assert semantic freshness, any ordinary tested position, or secrecy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalGenerators originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing originalGenerators beaconStandard serverStandard
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
abbrev Result (n : Nat) := (RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativeExperiment.State n Unit source) × Unit

/-- This initialized source control uses the constructor's original public output and literal actual callbacks. -/
noncomputable def profile (application : Slice U8) : ProbComp (Option (Result n)) :=
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  do
    let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n) (setup sharedTag hmac) generator view () 0 0#u64 ()
    match packet.1.ready with
    | none => pure none
    | some ready =>
      let result ← ((simulateQ (implementation sharedTag hmac ready.initial.created ready.initial.credential)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
          (array 32#usize ready.initial.public.identity.ed25519) ready.initial.public.mldsaPublic ready.initial.public.serverKeyId application)).run ready.initial.state).run ()
      pure (some result)

/-- Every supported complete cold run derives its installed peer internally, without any Ready, empty-state, pin, counter or token premise. -/
theorem installed (application : Slice U8) (one : application.val.length = 1) (outcome : Option (Result n))
    (supported : outcome ∈ support (profile sharedTag hmac application)) :
    ∃ result, outcome = some result ∧ ∃ encoded, result.1.1 = .ok (some (1#u64, encoded)) ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer := by
  let := originalCrypto sharedTag hmac
  let := originalLocal hmac
  simp only [profile, mem_support_bind_iff] at supported
  obtain ⟨packet, started, continued⟩ := supported
  obtain ⟨ready, returned, owned, _owners, _pool, _sessions, consumed, counter, matching, _configured, selected, found, vacant, _sourceVacant⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields sharedTag hmac ⟨packet, started⟩
  change packet.1.ready = some ready at returned
  rw [returned] at continued
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, normal⟩ := continued
  rw [owned] at called
  exact ⟨result, normal, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success sharedTag hmac ready.initial.created
    (array 32#usize ready.initial.public.identity.ed25519) ready.initial.public.mldsaPublic ready.initial.public.serverKeyId application one
    ready.initial.state consumed counter matching selected found vacant () result called⟩

/-- The public outcome checks only the real returned peer identifier. -/
def completed (outcome : Option (Result n)) : Bool :=
  outcome.any fun result => match result.1.1 with
    | .ok (some (identifier, _)) => identifier == 1#u64
    | _ => false

/-- Registration success is a public property of every supported original initialized control outcome. -/
theorem completed_true (application : Slice U8) (one : application.val.length = 1) (outcome : Option (Result n))
    (supported : outcome ∈ support (profile sharedTag hmac application)) : completed outcome = true := by
  obtain ⟨result, normal, encoded, response, _peer⟩ := installed sharedTag hmac application one outcome supported
  rw [normal]
  simp only [completed, Option.any_some, response, beq_self_eq_true]

private noncomputable def zeroRun {A : Type} (work : ProbComp A) : A :=
  Id.run (simulateQ (fun width => (pure (⟨0, Nat.zero_lt_succ width⟩ : Fin (width + 1)) : Id _)) work)
private theorem zero_supported {A : Type} (work : ProbComp A) : zeroRun work ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [zeroRun, simulateQ_pure, support_pure, Set.mem_singleton_iff]; rfl
  | query_bind width next ih =>
    change zeroRun (next ⟨0, Nat.zero_lt_succ width⟩) ∈ support (liftM (unifSpec.query width) >>= next)
    exact (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ width⟩, mem_support_query width _, ih _⟩

/-- The literal initialized source registration control has strictly positive public completion probability under its original samplers. -/
theorem positive (application : Slice U8) (one : application.val.length = 1) :
    0 < 𝒟[completed <$> profile (n := n) sharedTag hmac application] {true} := by
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [support_map]
  exact ⟨zeroRun (profile sharedTag hmac application), zero_supported _, completed_true sharedTag hmac application one _ (zero_supported _)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.installed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.completed_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.completed_true
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.positive
