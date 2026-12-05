-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The selected public target identifies its literal recorded Accept snapshot in the concrete Word source. Its packet, parsed ordinal, untouched early-KEM getter and successful typed result share those exact before/after states and the original recorded prefix and suffix. No later Build success or source-history equation is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept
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
/-- The selected Accept is recovered at its exact recorded data snapshot, before the early KEM getter. -/
theorem accept_snapshot (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : State) (initialCounter : before.1.1.parsedAccepts = 0) (initialMarker : before.2.kem.2 = none)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∃ (call : RegistrationNativeSecretWordTargetCall.Call State actualTyped
        (fun current => current.1.1.parsedAccepts) canonical t.1.val result.2.1.1.transcript designation.session)
      (left : List (Step FullState)) (chosen : Step FullState) (right : List (Step FullState)),
      result.2.2 = left ++ chosen :: right ∧ left.map entry = call.pre ∧ right.map entry = call.post ∧
      entry chosen = ⟨.inl (.inr (.accept call.raw)), some designation.session⟩ ∧
      call.first = chosen.before.2 ∧ call.last = chosen.after.2 ∧ call.first.2.kem.2 = none ∧
      Executed (full serverKid bounds actualTyped) (RegistrationNativeLedger.empty, before) left chosen.before ∧
      (chosen.reply, chosen.after) ∈ support ((full serverKid bounds actualTyped chosen.query).run chosen.before) ∧
      Executed (full serverKid bounds actualTyped) chosen.after right result.2.1 := by
  have original := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before result supported
  obtain ⟨pre, raw, packet, post, recorded, counted, decoded, canonicalAt⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept.frozen_accept
      setup.source.crypto canonical serverKid bounds actualTyped bit work before (result.1, result.2.1) original designation stored eligible budget t picked
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_executed
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before result supported
  have records := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_records
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before result supported
  obtain ⟨left, chosen, right, dataSplit, leftEntries, chosenEntry, rightEntries, prior, called, following⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split
      (full serverKid bounds actualTyped) actual pre ⟨.inl (.inr (.accept raw)), some designation.session⟩ post (records.trans recorded)
  rcases chosen with ⟨query, reply, first, last⟩
  cases chosenEntry
  have priorPath := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path _ prior
  have prefixTrace := RegistrationNativeSecretWordTargetPath.records (full serverKid bounds actualTyped)
    (fun current => current.1.transcript)
    (fun query current next reached => RegistrationNativeLedgerJournal.handler_records _ setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) serverKid bounds query current next reached) priorPath
  simp only [RegistrationNativeLedger.empty, List.nil_append, leftEntries] at prefixTrace
  have ordinal := RegistrationNativeSecretWordTargetPath.preserves (full serverKid bounds actualTyped)
    (fun current => current.2.1.1.parsedAccepts = RegistrationNativeEvents.parsedAcceptCount canonical current.1.transcript)
    (fun query current next valid reached => by
      simpa only [Nat.zero_add] using RegistrationNativeRegistrationTargetLedgerCounter.step_counter
        setup.source.crypto canonical actualTyped (fun current : State => current.1.1.parsedAccepts)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.counter_step
          setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets)
        serverKid bounds query 0 current (by simpa only [Nat.zero_add] using valid) next reached)
    priorPath (by simpa only [RegistrationNativeLedger.empty, RegistrationNativeEvents.parsedAcceptCount, List.filter_nil, List.length_nil] using initialCounter)
  rw [prefixTrace, counted] at ordinal
  have phase := RegistrationNativePlatformLorSourcePhase.path_keeps setup t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
    native (fun state : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK => state.kem) input
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract setup canonical route sign p.seed p.scalar p.candidate t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge)
    checks canonical source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) serverKid bounds
    (by unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
          at priorPath
        assumption) (fun _ => initialMarker)
  have typedCall := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.accept_typed
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds raw packet designation.session decoded first last called
  exact ⟨⟨pre, raw, packet, post, first.2, last.2, recorded, counted, decoded, ordinal, canonicalAt, typedCall⟩,
    left, ⟨.inl (.inr (.accept raw)), some designation.session, first, last⟩, right,
    dataSplit, leftEntries, rightEntries, rfl, rfl, rfl, phase (Nat.le_of_eq ordinal), prior, called, following⟩
#guard_full_output_values accept_snapshot includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_executed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_records, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.counter_step, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery.accept_typed, RegistrationNativePlatformLorSourcePhase.path_keeps, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept.accept_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept.accept_snapshot
