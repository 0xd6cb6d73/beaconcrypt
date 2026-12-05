-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand
import BeaconcryptCore.Computational.RegistrationNativeInstallKernelStorage
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Before a fresh session handle exists, the literal corrected Build cannot issue a material demand. The proof follows its actual one-use take and full current AD-hash source body, without assuming successful publication. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget) (p : Prefix KemSK)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "input" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh p.seed p.scalar
local notation "inside" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "native" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.closed (n := n) setup canonical route sign input inside provider
local notation "State" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.State n KemSK Platform source

local notation "actualTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceCall.typed (n := n)
  setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceCall.typed

/-- A handle not yet allocated cannot reach a material query in any corrected Build branch. -/
theorem body_empty (before : RegistrationNativeSecretWordMessage.ServerState) (handle : Nat)
    (missing : before.sessions.length ≤ handle) (application : Option (Slice U8))
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign
      (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application).run before).run previous)).AllQueriesSatisfy
      (fun query => match query with
        | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordMessage.eval p.candidate message)
        | .inr _ => True) := by
  apply (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from setup.source view failure allocation erased helper sign
    (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application before previous).mono
  intro query allowed
  cases query with
  | inl message =>
    obtain ⟨ready, taken, _same⟩ := allowed
    simp only [RegistrationNativeSecretWordServerMaterial.take, List.getElem?_eq_none missing, reduceCtorEq] at taken
  | inr effect => trivial
#guard_full_output_values body_empty includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty.body_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty.body_empty
