-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Query-level counter and raw-to-typed Accept receipts for the concrete current Word source retain each actual callback prestate and poststate, including failure and divergence handling. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery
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
/-- The literal actual typed source increments the parsed counter once for every parsed Accept outcome. -/
theorem counter_step (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × State)
    (supported : result ∈ support ((actualTyped query).run before)) :
    result.2.1.1.parsedAccepts = before.1.1.parsedAccepts + (RegistrationNativeSecretWordTargetCounter.isAccept query).toNat := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
    at supported
  exact RegistrationNativePlatformLorSourceAlignment.typed_counter setup checks canonical source sign t.2.val t.1.val
    (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) native query before result supported
/-- A supported original complete Accept gives the very same typed Accept prestate, poststate and successful handle. -/
theorem accept_typed (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (raw : Pqxdh.Bytes) (packet : registration.InitPacket) (handle : Nat)
    (decoded : RegistrationNativeWire.readInit canonical raw = some packet)
    (before after : RegistrationNativeLedger.State × State)
    (supported : (some handle, after) ∈ support ((RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds actualTyped
      (.inl (.inr (.accept raw)))).run before)) :
    (.ok (some handle), after.2) ∈ support ((actualTyped (.inr (.accept packet))).run before.2) := by
  rw [RegistrationNativeRegistrationTargetLedgerCounter.core_run, support_map] at supported
  obtain ⟨⟨reply, current⟩, reached, equal⟩ := supported
  have success : reply = some handle := congrArg Prod.fst equal
  have state : current = after.2 := congrArg (fun result => result.2.2) equal
  rw [success, state] at reached
  simp only [RegistrationNativeRawAdapter.handler, QueryImpl.apply_compose, RegistrationNativeRawAdapter.adapter,
    decoded, simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at reached
  obtain ⟨⟨response, endState⟩, nativeCall, returned⟩ := reached
  cases outcome : response with
  | fail error | div => simp [outcome, RegistrationNativeRawAdapter.resultOption] at returned
  | ok value =>
    simp only [outcome, RegistrationNativeRawAdapter.resultOption, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    simpa only [outcome] using nativeCall
#guard_full_output_values counter_step includes [RegistrationNativePlatformLorSourceAlignment.typed_counter]
#guard_full_output_values accept_typed includes [RegistrationNativeRegistrationTargetLedgerCounter.core_run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.counter_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.counter_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.accept_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.accept_typed
