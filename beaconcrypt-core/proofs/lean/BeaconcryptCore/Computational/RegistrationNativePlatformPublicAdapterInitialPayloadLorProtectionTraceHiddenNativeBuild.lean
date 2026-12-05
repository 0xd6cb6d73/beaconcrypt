-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild
/-! Literal corrected native Build material queries inherit selected descriptor protection from the same actual hidden snapshot history. All source effects and replies remain in the free tree before interpretation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild
section
variable {n : Nat} {A : Type}
private theorem realize_queries (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (predicate : RegistrationNativeRelatedFamily.Message → Prop)
    (work : OracleComp (RegistrationNativePlatformSecretWordBuild.Spec n) A)
    (safe : work.AllQueriesSatisfy (fun query => match query with
      | .inl message => predicate (RegistrationNativeSecretWordMessage.eval candidate message)
      | .inr _ => True)) :
    (simulateQ (RegistrationNativePlatformSecretWordBuild.realize candidate) work).AllQueriesSatisfy
      (fun query => match query with | .inl message => predicate message | .inr _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rcases query with message | effect
    all_goals simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformSecretWordBuild.realize,
      allQueriesSatisfy_query_bind_iff] at safe ⊢
    all_goals exact ⟨safe.1, fun reply => ih reply (safe.2 reply)⟩
end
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
local notation "FullState" => RegistrationNativeLedger.State × State
local notation "full" => RegistrationNativeFullCompiler.handler setup.source.crypto canonical
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step Executed entry)
/-- Every actual selected-session Build has only protected native material messages, before any result or publication success. -/
theorem history_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before : State) (ownersEmpty : before.1.1.beacons = []) (keysEmpty : before.2.kem.1.keys = []) (initialCounter : before.1.1.parsedAccepts = 0) (initialMarker : before.2.kem.2 = none)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∀ snapshot ∈ result.2.2, ∀ application : Option Pqxdh.Bytes,
      snapshot.query = .inl (.inr (.build designation.session application)) →
      ∀ previous : RegistrationNativePlatformBoundCompiler.PublicState Platform,
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source view failure allocation
        erased helper sign (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer)
        ((RegistrationNativePlatformServerFrontendProgram.program designation.session (RegistrationNativeRawAdapter.application application)).run
          (snapshot.before.2.1.1.server.eval p.candidate))).run previous).AllQueriesSatisfy
        (fun query => match query with
          | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate message
          | .inr _ => True) := by
  intro snapshot member application queried previous
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.builds_selected
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    drawn serverKid bounds bit work bounded before ownersEmpty keysEmpty initialCounter initialMarker result supported
    designation stored eligible unchanged picked snapshot member application queried previous
  have realized := realize_queries p.candidate
    (RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate) _ selected
  rw [← RegistrationNativePlatformSecretWordBuild.body_source setup.source view failure allocation erased helper sign
    (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer p.candidate designation.session
    (RegistrationNativeRawAdapter.application application) snapshot.before.2.1.1.server previous]
  simpa only [AllQueriesSatisfy, isQueryBound_map_iff] using realized
#guard_full_output_values history_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.builds_selected, RegistrationNativePlatformSecretWordBuild.body_source, realize_queries]
#guard_full_output_values history_selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild.history_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild.history_selected
