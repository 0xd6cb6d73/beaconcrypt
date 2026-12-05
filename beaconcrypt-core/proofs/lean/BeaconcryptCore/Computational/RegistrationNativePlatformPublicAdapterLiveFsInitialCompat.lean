-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompatProfile
/-! The J conjunct of an initial-payload live-read game agrees exactly with each original no-read experiment after embedding its client. Full live forward-secrecy eligibility remains the original J together with the deterministic source witness and initial freshness, and therefore implies J without a reverse implication. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M run)
open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution (Platform)
section Configured
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable [AdapterServerConstructorPrimitive.Standard]


local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The original frozen J decision, evaluated on the unchanged actual combined execution. -/
noncomputable def jEligibleGame (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := source) (KemSK := KemSK)) A) :
    StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sampledProductionProfile (n := n) configuration
    identityIndex identifier rng adversary (fun _ _ output =>
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible setup.source.crypto codec
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1))

/-- Original J and original correctness retain the same false default on terminal failure or divergence. -/
noncomputable def jGuessingGame (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := source) (KemSK := KemSK)) A)
    (guess : RegistrationNativeExperiment.Public → A → Bool) : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sampledProductionProfile (n := n) configuration
    identityIndex identifier rng adversary (fun publication bit output =>
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect setup.source.crypto codec
        (guess publication) bit
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1) output.1)

/-- No-read embedding recovers the original eligible game exactly, including its persistent poststate. -/
theorem no_disclosure_eligible (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) :
    jEligibleGame (n := n) configuration identityIndex identifier rng
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication)) =
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration
      identityIndex identifier rng adversary := by
  simpa only [jEligibleGame, RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate,
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome] using
    (no_read_sampled_profile (n := n) configuration identityIndex identifier rng adversary
      (fun _ _ output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible
        setup.source.crypto codec output.2.2.2))

/-- No-read embedding recovers the original guessing game with its unchanged hidden bit and default guess. -/
theorem no_disclosure_guessing (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (guess : RegistrationNativeExperiment.Public → A → Bool) :
    jGuessingGame (n := n) configuration identityIndex identifier rng
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication)) guess =
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n) configuration
      identityIndex identifier rng adversary guess := by
  simpa only [jGuessingGame, RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate,
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome] using
    (no_read_sampled_profile (n := n) configuration identityIndex identifier rng adversary
      (fun publication bit output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect
        setup.source.crypto codec (guess publication) bit output.2.2.2 output.1))

/-- Both original J-only experiments are recovered exactly by the same no-read client embedding. -/
theorem no_disclosure (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (guess : RegistrationNativeExperiment.Public → A → Bool) :
    (jEligibleGame (n := n) configuration identityIndex identifier rng
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration
        identityIndex identifier rng adversary) ∧
    (jGuessingGame (n := n) configuration identityIndex identifier rng
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication)) guess =
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n) configuration
        identityIndex identifier rng adversary guess) :=
  ⟨no_disclosure_eligible configuration identityIndex identifier rng adversary,
    no_disclosure_guessing configuration identityIndex identifier rng adversary guess⟩

end Configured

section Subevent
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}

/-- Actual live initial-payload eligibility implies original J while retaining its extra witness and freshness gate. -/
theorem subevent (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n source KemSK R P Value)
    (held : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible crypto wire budget output = true) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto.crypto
      (RegistrationNativeWire.ledgerCodec wire)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1) = true :=
  ((RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff crypto wire budget output).mp held).1

end Subevent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jGuessingGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jGuessingGame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure_eligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure_guessing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure_guessing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.subevent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.subevent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_sampled_profile,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_profile,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_chronology,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.program_no_disclosure]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.subevent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff]
