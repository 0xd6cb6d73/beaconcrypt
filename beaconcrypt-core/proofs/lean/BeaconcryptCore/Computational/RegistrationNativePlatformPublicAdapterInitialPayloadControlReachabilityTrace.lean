-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace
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


open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource (bounds)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)

noncomputable def traceProgram (bit : Bool) : ProbComp (Option (PublicResult Bool)) := do
  let initialized ← RegistrationNativeExperiment.start (n := 1) setup source ensureInit 0 0#u64
  match initialized with
  | none => pure none
  | some initial =>
      let result ← (RegistrationNativePlatformOrdinaryExperiment.run setup checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation initial.created source initial.credential
        configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds .P
        (nativeAdversary bit client initial.public) initial.state).run ()
      pure (some (publicResult result.1.1.1))

noncomputable def zeroRun {A : Type} (work : ProbComp A) : A :=
  Id.run (simulateQ (fun width => (pure (⟨0, Nat.zero_lt_succ width⟩ : Fin (width + 1)) : Id _)) work)

noncomputable def summary (bit : Bool) : Option (Bool × Option (Nat × Bool × Nat)) :=
  (zeroRun (traceProgram bit)).map fun result =>
    (result.answer, result.selected.map fun target => (target.session, target.tokenPresent, target.before.length))



/-- A deterministic zero-answer path is an actual supported path of the original finite uniform program; no source sampler is replaced in the experiment. -/
theorem zero_supported {A : Type} (work : ProbComp A) : zeroRun work ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [zeroRun, simulateQ_pure, support_pure, Set.mem_singleton_iff]; rfl
  | query_bind width next ih =>
    change zeroRun (next ⟨0, Nat.zero_lt_succ width⟩) ∈ support
      (liftM (unifSpec.query width) >>= next)
    exact (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ width⟩,
      mem_support_query width _, ih _⟩

/-- The unchanged original eligibility decision observes precisely this complete ordinary source trace, including startup failure and the persistent platform output. -/
theorem ordinary_trace (bit : Bool) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.ordinary bit).run () =
      (fun optional => (optional.any (RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto
        (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)), ())) <$> traceProgram bit := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.ordinary
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile
    RegistrationNativePlatformOrdinaryExperiment.profile traceProgram
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  apply bind_congr
  intro initialized
  cases initialized with
  | none => simp only [StateT.run_pure, map_pure, Option.any_none]
  | some initial =>
    simp only [StateT.run_map, Functor.map_map, Option.any_some]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.ordinary_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.ordinary_trace
