-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual frozen initial-payload public target locates its same canonical successful Accept and pre-getter phase on the concrete hidden-prefix Word source, before any challenge-Build success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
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

/-- The concrete current canonical Word source at the actual hidden prefix, with its genuine selected-owner early provider. -/
noncomputable def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT State ProbComp) :=
  RegistrationNativePlatformLorStatefulSupport.typed native
    (RegistrationNativePlatformSecretWordFrontend.handler setup checks canonical source sign t.2.val t.1.val
      (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
      (RegistrationNativePlatformConcreteSource.writer reservePackets))

local notation "actualTyped" => typed (n := n) setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets

/-- A frozen eligible public target locates its same actual selected Accept and untouched pre-getter marker on this source path, without requiring later Build success. -/
theorem frozen_call (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : State) (initialCounter : before.1.1.parsedAccepts = 0) (initialMarker : before.2.kem.2 = none)
    (result : (A × Monitor) × (RegistrationNativeLedger.State × State))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∃ call : RegistrationNativeSecretWordTargetCall.Call State actualTyped
      (fun current => current.1.1.parsedAccepts) canonical t.1.val result.2.1.transcript designation.session,
      call.first.2.kem.2 = none ∧
      ∃ first last : RegistrationNativeLedger.State × State,
        call.first = first.2 ∧ call.last = last.2 ∧
        RegistrationNativeSecretWordTargetPath.Path (RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds actualTyped)
          (RegistrationNativeLedger.empty, before) call.pre first ∧
        (some designation.session, last) ∈ support ((RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds actualTyped
          (.inl (.inr (.accept call.raw)))).run first) ∧
        RegistrationNativeSecretWordTargetPath.Path (RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds actualTyped)
          last call.post result.2 := by
  have accepted := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept.frozen_accept
    setup.source.crypto canonical serverKid bounds actualTyped bit work before result supported designation stored eligible budget t picked
  exact RegistrationNativePlatformLorSourceAcceptedCall.accepted_call setup checks canonical source sign
    t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) native t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
    (fun state : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK => state.kem) input
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract setup canonical route sign p.seed p.scalar p.candidate t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge)
    serverKid bounds .P (compile bit work {}) before initialCounter initialMarker result supported designation.session accepted
#guard_full_output_values typed includes [RegistrationNativePlatformLorStatefulSupport.typed, RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler, RegistrationNativePlatformConcreteSource.writer]
#guard_full_output_values frozen_call includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept.frozen_accept, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract, RegistrationNativePlatformLorSourceAcceptedCall.accepted_call]

#guard_full_output_values typed excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.frozen_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.frozen_call
