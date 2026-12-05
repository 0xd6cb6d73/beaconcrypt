-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand
import BeaconcryptCore.Computational.RegistrationNativeSelectiveHiddenDemand
import BeaconcryptCore.Computational.RegistrationNativeInstallKernelStorage
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Every material request of the actual corrected Build is selected when its original accepted capability carried the marked protected descriptor. Actual chronological callbacks establish token identity; consumed tokens produce no demand. All later AD-hash, reservation and publication failures remain possible. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand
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
local notation "native" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler (n := n) setup canonical route sign p.seed p.scalar p.candidate (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "State" => (RegistrationNativePlatformSecretWordOrdinary.State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)

local notation "actualTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed (n := n)
  setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
attribute [local irreducible] RegistrationNativePlatformLorSourceAcceptFrontend.Retained

omit primitive in
private theorem taken_stored (handle : Nat) (before : RegistrationNativeSecretWordMessage.ServerState)
    (ready : RegistrationNativeSecretWordMessage.ServerReady)
    (taken : (RegistrationNativeSecretWordServerMaterial.take handle before).1 = some ready) :
    before.sessions[handle]? = some (some ready) := by
  unfold RegistrationNativeSecretWordServerMaterial.take at taken
  split at taken <;> simp_all
/-- Every material demand in the corrected Build uses the original selected protected descriptor, even if the body later fails or its token was already consumed. -/
theorem body_selected (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {before after : RegistrationNativeLedger.State × State} {entries : List RegistrationNativeInterface.Entry}
    (actual : RegistrationNativeSecretWordTargetPath.Path
      (RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds actualTyped) before entries after)
    (handle : Nat) (ready : RegistrationNativeSecretWordMessage.ServerReady)
    (stored : before.2.1.1.server.sessions[handle]? = some (some ready))
    (atom : ready.reference.kem = .atom)
    (protectedHead : ∀ key, input ready.reference = some key → inside key.head = true)
    (application : Option (Slice U8)) (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign
      (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application).run after.2.1.1.server).run previous)).AllQueriesSatisfy
      (fun query => match query with
        | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordMessage.eval p.candidate message)
        | .inr _ => True) := by
  apply (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from setup.source view failure allocation erased helper sign
    (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application after.2.1.1.server previous).mono
  intro query allowed
  cases query with
  | inl message =>
    obtain ⟨other, taken, rfl⟩ := allowed
    have same := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions.path_ready
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds actual handle ready other stored (taken_stored handle after.2.1.1.server other taken)
    subst other
    exact fun bytes realized => RegistrationNativeSelectiveHiddenDemand.selected_descriptor
      setup.joint setup.dh p.seed p.scalar p.candidate (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))
      ready.reference bytes atom protectedHead realized
  | inr effect => trivial

#guard_full_output_values body_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions.path_ready, RegistrationNativeSelectiveHiddenDemand.selected_descriptor]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand.body_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand.body_selected
