-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceSessions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The exact selected Accept snapshot in the actual current closed Word source retains its marked protected Ready at the freshly allocated handle. Its recorded prefix and suffix, dynamic transcript AD source, and all later failed Build paths are preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady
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
/-- The same recorded selected Accept retains its protected marked descriptor at its fresh one-use handle. -/
theorem ready_snapshot (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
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
    ∃ (call : RegistrationNativeSecretWordTargetCall.Call State actualTyped
        (fun current => current.1.1.parsedAccepts) canonical t.1.val result.2.1.1.transcript designation.session)
      (left : List (Step FullState)) (chosen : Step FullState) (right : List (Step FullState)),
      result.2.2 = left ++ chosen :: right ∧ left.map entry = call.pre ∧ right.map entry = call.post ∧
      entry chosen = ⟨.inl (.inr (.accept call.raw)), some designation.session⟩ ∧
      call.first = chosen.before.2 ∧ call.last = chosen.after.2 ∧ call.first.2.kem.2 = none ∧
      Executed (full serverKid bounds actualTyped) (RegistrationNativeLedger.empty, before) left chosen.before ∧
      (chosen.reply, chosen.after) ∈ support ((full serverKid bounds actualTyped chosen.query).run chosen.before) ∧
      Executed (full serverKid bounds actualTyped) chosen.after right result.2.1 ∧
      ∃ ready : RegistrationNativeSecretWordMessage.ServerReady,
        call.last.1.1.server.sessions[designation.session]? = some (some ready) ∧
        ready.reference.kem = .atom ∧
        (∀ key, input ready.reference = some key → inside key.head = true) ∧
        designation.session = call.first.1.1.server.sessions.length := by
  obtain ⟨call, left, chosen, right, dataSplit, leftEntries, rightEntries, chosenEntry, firstEq, lastEq, marker, prior, called, following⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept.accept_snapshot
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds bit work before initialCounter initialMarker result supported designation stored eligible picked
  have original := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before result supported
  obtain ⟨ready, readyStored, atom, protectedHead⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt.ready_at_call
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      drawn serverKid bounds bit work bounded before ownersEmpty keysEmpty (result.1, result.2.1) original designation stored eligible unchanged picked call marker
  have fresh := RegistrationNativePlatformLorSourceSessions.typed_fresh setup checks canonical source sign
    t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) native call.packet designation.session call.first call.last
    (by have reached := call.reached
        unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
          at reached
        assumption)
  exact ⟨call, left, chosen, right, dataSplit, leftEntries, rightEntries, chosenEntry, firstEq, lastEq,
    marker, prior, called, following, ready, readyStored, atom, protectedHead, fresh⟩

#guard_full_output_values ready_snapshot includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept.accept_snapshot, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt.ready_at_call, RegistrationNativePlatformLorSourceSessions.typed_fresh]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady.ready_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady.ready_snapshot
