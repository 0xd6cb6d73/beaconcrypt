-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay

/-! The original initialized concrete public client reaches unchanged frozen eligibility with a nonempty equal-length challenge even though the later peer reservation refuses Build. All native seed/scalar and startup pin-hash sampling stays in the actual source experiment. The insecure control primitives are a reachability witness only, not security assumptions or a secrecy proof. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult)
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.original
  RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile

/-- Every supported complete initialized source control trace satisfies the original public eligibility event, including its later refused Build reply. -/
theorem trace (bit : Bool) (outcome : Option (PublicResult Bool))
    (supported : outcome ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.traceProgram bit)) :
    outcome.any (RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto codec) = true := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.traceProgram,
    mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, startedSome, _credential, owners, _pool, _sessions⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupSuccess.startup initialized started
  obtain ⟨sameInitial, sameSome, consumed⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.startup initialized started
  have initialEq : sameInitial = initial := Option.some.inj (sameSome.symm.trans startedSome)
  rw [initialEq] at consumed
  cases startedSome
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, returned⟩ := continued
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.original_source] at called
  have good := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.ordinary
    initial.created initial.credential initial.public bit initial.state owners consumed () result called
  rw [returned]
  exact good

/-- The literal initialized source profile has an actual supported eligible run; its original uniform samplers are never replaced by the witness. -/
theorem reachable (bit : Bool) :
    (true, ()) ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile bit).run ()) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.source,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.ordinary_trace, support_map]
  let outcome := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zeroRun
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.traceProgram bit)
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.traceProgram bit)
  refine ⟨outcome, supported, ?_⟩
  exact Prod.ext (trace bit outcome supported) rfl

/-- The unchanged eligibility event has strictly positive probability in the complete initialized concrete control profile. -/
theorem positive (bit : Bool) :
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile bit).run' ()] {true} := by
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [StateT.run'_eq, support_map]
  exact ⟨(true, ()), reachable bit, rfl⟩

/-- The literal initialized public-wrapper source itself has positive eligibility mass with the actual equal nonempty challenge and refused postdispatch Build. -/
theorem source_positive (bit : Bool) :
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := 1)
      configuration 0 0#u64 () bit RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client
      (fun _ output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec
        (RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.eraseOutcome output).2.2.2)).run' ()] {true} := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.source]
  exact positive bit

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.reachable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive
