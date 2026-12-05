-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaqueSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient
/-! The constructed adaptive initial-payload client reaches the existing opaque root/material experiment with its actual related-family, key-schedule, one-CCA and initialized-recovery losses. The challenge bit is a fixed external parameter of this comparison; no extra source coin is sampled. Initial AEAD idealization and bit-independent final observation are separate subsequent steps. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)

/-- Final network observation excludes the legitimate private Finish application history. -/
structure PublicResult (A : Type) where
  publication : RegistrationNativeExperiment.Public
  answer : A
  selected : Option RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.PublicTarget
  transcript : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry

def publicResult {A : Type} (result : RegistrationNativeExperiment.Public × (A × Monitor)) : PublicResult A :=
  ⟨result.1, result.2.1, result.2.2.selected, result.2.2.transcript⟩

def nativeAdversary {A : Type} (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) :
    RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec .P) (RegistrationNativeExperiment.Public × (A × Monitor)) :=
  fun publication => (fun result => (publication, result)) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit (adversary publication) {}

def sourceAdversary {A : Type} (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) :
    RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) (RegistrationNativeExperiment.Public × (A × Monitor)) :=
  fun publication => (fun result => (publication, result)) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile bit (adversary publication) {}

def decision {A : Type} (event : PublicResult A → Bool)
    (result : (RegistrationNativeExperiment.Public × (A × Monitor)) × RegistrationNativeLedger.State)
    (_ : RegistrationNativePlatformPublicWorldObservation.RecordView) : Bool := event (publicResult result.1)

/-- The source-facing compiler and the concrete native client are exactly the two established per-query compilers. -/
theorem compile_source {A : Type} (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (publication : RegistrationNativeExperiment.Public) :
    RegistrationNativePlatformPublicAdapterInterface.compile .P (sourceAdversary bit adversary publication) =
      nativeAdversary bit adversary publication := by
  unfold sourceAdversary nativeAdversary RegistrationNativePlatformPublicAdapterInterface.compile
  rw [simulateQ_map]
  exact congrArg (Functor.map (fun result => (publication, result)))
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_native bit (adversary publication) {})

/-- Challenge attempts and rejected requests retain all fourteen actual public command coordinates. -/
theorem compile_bound {A : Type} (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication)) :
    ∀ publication, RegistrationNativeInterface.Respects budget (nativeAdversary bit adversary publication) := by
  intro publication kind
  simpa only [nativeAdversary, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound budget bit
      (adversary publication) (bounded publication) {} kind

variable {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (event : PublicResult A → Bool)

noncomputable def actual (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (budget : PqxdhDeploymentInterface.Budget) (previous : Platform) : ProbComp Bool :=
  RegistrationNativePlatformG3UniformOpaqueSource.actual setup checks wire route source ensureInit identityIndex serverKeyId
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (nativeAdversary bit adversary) (decision event) representation budget previous

noncomputable def hidden (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ProbComp Bool :=
  RegistrationNativePlatformG3UniformOpaqueSource.hidden setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (nativeAdversary bit adversary) (decision event) budget selected previous

noncomputable def initialLoss (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ℝ :=
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (nativeAdversary bit adversary) (decision event) budget selected previous

noncomputable def kemLoss (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ℝ :=
  RegistrationNativePlatformG3UniformOpaqueSource.kemLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (nativeAdversary bit adversary) (decision event) budget selected previous

noncomputable def recoveryLoss (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ℝ≥0∞ :=
  RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
    (nativeAdversary bit adversary) budget selected previous

/-- The actual adaptive client reaches the opaque warm material experiment with explicit existing losses and no caller source/game equality. This is a material comparison, not a completed plaintext-confidentiality theorem. -/
theorem source_distance (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    ENNReal.ofReal ((actual setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event representation budget previous).boolDistance
      (hidden setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget selected previous)) ≤
      ENNReal.ofReal (initialLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget selected previous +
        kemLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget selected previous) +
      recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary budget selected previous :=
  RegistrationNativePlatformG3UniformOpaqueSource.source_distance setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
    (nativeAdversary bit adversary) (decision event) representation correct functional budget
    (compile_bound bit adversary budget bounded) selected previous candidate

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.source_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.source_distance
