-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates
import BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates
import BeaconcryptCore.Computational.RegistrationNativeRecordPackage
import BeaconcryptCore.Computational.RegistrationNativeRecordViewCrypto
/-! Actual archival startup, KEM preparation and post work submit no record plaintext. The actual gated source retains its public Slice and admitted-fresh byte caps, so every selected full-output validation client receives a source-derived plaintext budget. No caller WorldBound or resource certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlaintextPredicates (WorldBound payloadCap coins_worldBound)
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I}
/-- Every actual World startup sampler and private Server initialization emits no ordinary record-send plaintext, for every startup failure outcome. -/
theorem startup_world_bound (maximum : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) setup source ensureInit
      identityIndex serverKeyId).AllQueriesSatisfy (WorldBound maximum) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW
  refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
  rintro ⟨_ | created, _⟩
  · trivial
  · refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
    intro generated
    cases generated with
    | none => trivial
    | some credential =>
      refine allQueriesSatisfy_bind ?_ ?_
      · simp [AllQueriesSatisfy, isQueryBound_query_iff, WorldBound]
      · intro _
        refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
        intro initialized
        split <;> trivial
private theorem post_world_bound {Out : Type} (maximum : Nat) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld (n := n) hmac) work).AllQueriesSatisfy
      (WorldBound maximum) := by
  apply RegistrationNativePlaintextPredicates.simulate_queries _ (fun _ => True) (WorldBound maximum) work
    (RegistrationNativePlaintextPredicates.queries_true work)
  rintro (coin | (⟨key, message⟩ | bytes)) _ <;>
    simp [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld,
      PqxdhRecordLiftInterface.effectLift, AllQueriesSatisfy, isQueryBound_query_iff, WorldBound]
private theorem post_step_world_bound {State Value Out : Type} (maximum : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → State → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (outcome : RegistrationNativeEntropyRun.Outcome State Value) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep (n := n) hmac continuation outcome).AllQueriesSatisfy
      (WorldBound maximum) := by
  rcases outcome with _ | ⟨born, ⟨value, ledger⟩, state⟩
  · trivial
  · simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep,
      AllQueriesSatisfy, isQueryBound_map_iff] using post_world_bound (n := n) maximum hmac (continuation value state)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error Value Out : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual archival World client derives its plaintext cap from original public Slice sizes and admitted fresh-message lengths, independently of query counts, samplers and callback resource certificates. -/
theorem work_with_world_bound (hidden : Bool)
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId hidden target).AllQueriesSatisfy (WorldBound (payloadCap bounds)) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith
  refine allQueriesSatisfy_bind (startup_world_bound (payloadCap bounds) setup source ensureInit identityIndex serverKeyId) ?_
  intro started
  cases started with
  | none => trivial
  | some initial =>
    refine allQueriesSatisfy_bind (coins_worldBound (payloadCap bounds) _) ?_
    intro prepared
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
    refine allQueriesSatisfy_bind ?_ ?_
    · exact RegistrationNativePlatformGatedPlaintextPredicates.program_worldBound (payloadCap bounds) _ _
        setup.source.crypto _ initial.public.serverKeyId bounds (Nat.le_max_right _ _) .P _ initial.created _
        ((RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded .P (first initial.public)).mono
          (fun query fits => RegistrationNativePlaintextPredicates.inputBound_mono (Nat.le_max_left _ _) query fits))
    · intro outcome
      exact post_step_world_bound (payloadCap bounds) setup.hmac _ outcome
variable {Reader Response : Type}
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact selected full-output record client at actual archival work has the source-derived payload cap, using its existing one-seal property and a pure decision observer. -/
theorem selected_plaintext_bound (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (observe : RegistrationNativeRecordPackage.View n
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n source KemSK P) (Value × Out) → Bool)
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (step : Fin (PqxdhRecordLiftIdeal.hops n budget)) :
    AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
      (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
        (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route
          (RegistrationNativeRecordPackage.client
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) configuration bounds first second budget previous
              ensureInit identityIndex serverKeyId target))
          (RegistrationNativeRecordViewCrypto.decision observe) budget step)) (payloadCap bounds) := by
  apply PqxdhRecordLiftPlaintextPredicates.selected_plaintextBound (payloadCap bounds) setup codec route _ _ 0
    (RegistrationNativeRecordViewCrypto.decision_coins observe) budget step
  apply PqxdhRecordLiftPlaintextPredicates.cbor_client_worldBound
  rw [AllQueriesSatisfy, isQueryBound_map_iff]
  exact work_with_world_bound configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_world_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.work_with_world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.work_with_world_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.selected_plaintext_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.selected_plaintext_bound
