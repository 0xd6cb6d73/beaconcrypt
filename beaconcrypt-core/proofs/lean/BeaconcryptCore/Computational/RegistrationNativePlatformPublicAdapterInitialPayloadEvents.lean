-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler
/-! The requested eligibility and guessing events use only the frozen public target and public adversary answer. Their source identities include every Rust result: failure and divergence retain eligibility and use the specified default guess false. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ publicTarget)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {R A Reader Response : Type}
open Classical

noncomputable def eligible (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (target : Option PublicTarget) : Bool := target.any (fun target => decide (PublicJ crypto codec target))

noncomputable def eligibilityEvent (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (result : PublicResult A) : Bool := eligible crypto codec result.selected

noncomputable def guessingEvent (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (bit : Bool) (result : PublicResult A) : Bool :=
  eligible crypto codec result.selected && decide (guess result.publication result.answer = bit)

noncomputable def eligibilityFailure (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (_ : RegistrationNativeExperiment.Public) (target : Option PublicTarget) (_ : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry) : Bool :=
  eligible crypto codec target

noncomputable def guessingFailure (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bit : Bool) (_ : RegistrationNativeExperiment.Public) (target : Option PublicTarget)
    (_ : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry) : Bool :=
  eligible crypto codec target && decide (false = bit)

/-- Actual secret token contents are absent from the source eligibility event's public projection. -/
theorem eligible_trace (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (trace : Private R) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec trace =
      eligible crypto codec (trace.selected.map (fun receipt => publicTarget receipt.target)) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible, eligible, Option.any_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public]

/-- The exact same unconditioned eligibility event survives normal return, failure and divergence. -/
theorem observe_eligible (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (publication : RegistrationNativeExperiment.Public)
    (outcome : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) (trace : Private R) :
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.observe
      (eligibilityEvent crypto codec) (eligibilityFailure crypto codec) publication outcome trace =
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec trace := by
  rw [eligible_trace]
  cases outcome with
  | ok pair => cases pair; rfl
  | fail error | div => rfl

/-- The actual source winning event uses the public answer and the fixed public default on terminal failure; eligibility is never conditioned on publication success. -/
theorem observe_guessing (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (bit : Bool) (publication : RegistrationNativeExperiment.Public)
    (outcome : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) (trace : Private R) :
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.observe
      (guessingEvent crypto codec guess bit) (guessingFailure crypto codec bit) publication outcome trace =
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect crypto codec (guess publication) bit trace outcome := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect
  rw [eligible_trace]
  cases outcome with
  | ok pair => cases pair; rfl
  | fail error | div => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.observe_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.observe_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.observe_guessing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents.observe_guessing
