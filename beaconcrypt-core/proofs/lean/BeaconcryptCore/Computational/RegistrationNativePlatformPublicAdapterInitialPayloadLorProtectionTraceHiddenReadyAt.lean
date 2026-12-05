-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained
import BeaconcryptCore.Computational.RegistrationNativeSecretWordTargetProtected
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The selected actual Accept receipt, including its literal recorded states, retains an atom descriptor and protected static-DH head. Frozen public publication and prekey receipts are derived from the same original run; no later Build response or installation success is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt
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

/-- The same actual selected Accept retains an atom descriptor whose defined native input is protected, before any later Build succeeds. -/
theorem ready_at_call (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before : State) (ownersEmpty : before.1.1.beacons = []) (keysEmpty : before.2.kem.1.keys = [])
    (result : (A × Monitor) × (RegistrationNativeLedger.State × State))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t)
    (call : RegistrationNativeSecretWordTargetCall.Call State actualTyped
      (fun current => current.1.1.parsedAccepts) canonical t.1.val result.2.1.transcript designation.session)
    (marker : call.first.2.kem.2 = none) :
    ∃ ready : RegistrationNativeSecretWordMessage.ServerReady,
          call.last.1.1.server.sessions[designation.session]? = some (some ready) ∧
          ready.reference.kem = .atom ∧
          ∀ key, input ready.reference = some key → inside key.head = true := by
  obtain ⟨raw, candidate, keys, rawFound, candidateFound, keysFound, kemKey⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication.frozen_key
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      drawn serverKid bounds bit work bounded before ownersEmpty keysEmpty result supported designation stored picked
  have prekey := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey.frozen_prekey
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before ownersEmpty result supported designation stored eligible unchanged picked
  simp only [RegistrationNativePrekeyEvents.acceptedAt, rawFound, Option.bind_some, candidateFound, keysFound,
    Option.map_some, Option.some.injEq] at prekey
  have original := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.accepted
    setup.source.crypto canonical serverKid bounds actualTyped bit work before result supported designation stored raw rawFound
  have consistent := RegistrationNativeFullCompiler.ledger_projection setup.source.crypto canonical serverKid bounds actualTyped .P
    (compile bit work {}) before result supported
  rw [consistent, call.canonical, Option.some.injEq] at original
  rw [← original, RegistrationNativeKemPublicTarget.candidate_read canonical call.raw call.packet call.decoded, Option.some.injEq] at candidateFound
  rw [← candidateFound] at keysFound
  have matching : (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate call.packet)).map
      (fun value => value.2.pqKey) = some p.profile.publicKey := by
    rw [keysFound, Option.map_some, kemKey]
  have retained := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained.typed_retained
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    call.packet call.first call.last designation.session call.selected marker matching call.reached
  unfold RegistrationNativePlatformLorSourceAcceptFrontend.Retained at retained
  obtain ⟨ready, authenticated, collected, readyStored, reference, _agreement, _verified, _ciphertext, _collectedAtom, atom, collectedKeys⟩ := retained
  have collectedPrekey : collected.plain.verified.keys.prekey = setup.dh.publicKey p.scalar :=
    (congrArg (fun value => value.2.prekey) (Option.some.inj (collectedKeys.symm.trans keysFound))).trans prekey
  refine ⟨ready, readyStored, atom, ?_⟩
  intro key realized
  rw [reference] at realized
  exact RegistrationNativeSecretWordTargetProtected.server_inside setup p.seed p.scalar p.candidate collected collectedPrekey key realized


#guard_full_output_values ready_at_call includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication.frozen_key, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey.frozen_prekey, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRetained.typed_retained, RegistrationNativeSecretWordTargetProtected.server_inside]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt.ready_at_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt.ready_at_call
