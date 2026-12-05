-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptFrontend
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual selected typed Accept retains its marked KEM descriptor and authenticated packet before any later Build. Local opacity keeps source execution suspended during binder inspection; the proof explicitly unfolds that same source. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained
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

attribute [local irreducible] RegistrationNativePlatformLorSourceAcceptFrontend.Retained
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed

/-- The concrete hidden-prefix selected typed Accept stores the exact same actual marked descriptor and authenticated packet, independently of any later Build. -/
theorem typed_retained (packet : registration.InitPacket) (before after : State) (handle : Nat)
    (selectedCall : before.1.1.parsedAccepts = t.1.val) (marker : before.2.kem.2 = none)
    (matching : (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet)).map (fun keys => keys.2.pqKey) = some p.profile.publicKey)
    (supported : (.ok (some handle), after) ∈ support ((actualTyped (.inr (.accept packet))).run before)) :
    RegistrationNativePlatformLorSourceAcceptFrontend.Retained setup.source.crypto packet p.profile.challenge after.1.1.server handle := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
    at supported
  apply RegistrationNativePlatformLorSourceAcceptFrontend.typed_retained (n := n) (Platform := Platform)
    (Private := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) (E := E) setup checks native reserveRegistration
    t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
    (fun state : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK => state.kem) input
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract setup canonical route sign p.seed p.scalar p.candidate t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge)
    canonical source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) packet before after handle selectedCall marker matching
  assumption
#guard_full_output_values typed_retained includes [RegistrationNativePlatformLorSourceAcceptFrontend.typed_retained, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained.typed_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained.typed_retained
