-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourcePublication
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceBornKey
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourcePrekeyPublication
/-! The original frozen unchanged-prekey event and same actual source bundle identify the selected static-DH public input before challenge Build executes or succeeds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey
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

/-- The original unchanged-prekey branch identifies the same selected static-DH public input before challenge Build success. -/
theorem frozen_prekey (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : State) (ownersEmpty : before.1.1.beacons = [])
    (result : (A × Monitor) × (RegistrationNativeLedger.State × State))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    RegistrationNativePrekeyEvents.acceptedAt setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix designation.before) designation.session = some (setup.dh.publicKey p.scalar) := by
  have pinned := (RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.split setup.source.crypto
    (RegistrationNativeWire.ledgerCodec canonical) designation eligible).resolve_right unchanged
  obtain ⟨raw, candidate, keys, accepted, candidateFound, keysFound, ownerBound, publishes, _minimal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner setup.source.crypto canonical budget designation t picked
  have pinnedAt := pinned candidate keys t.2.val
    (by rw [accepted, Option.bind_some, candidateFound]) keysFound ownerBound publishes
  obtain ⟨published, publishedAt, _identity, _pq⟩ := publishes
  obtain ⟨publishedRaw, bundled, _publishedRead⟩ := Option.bind_eq_some_iff.mp publishedAt
  have fullBundle := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled
    setup.source.crypto canonical serverKid bounds actualTyped bit work before result supported designation stored t.2.val publishedRaw bundled
  have sourceKey := RegistrationNativePlatformLorSourcePrekeyPublication.published_at
    setup checks source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper reservePackets native serverKid bounds .P (compile bit work {}) before result ownersEmpty supported publishedRaw fullBundle
  exact pinnedAt.trans ((RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published_prekey
    setup.source.crypto canonical serverKid bounds actualTyped bit work before result supported designation stored t.2.val publishedRaw bundled).trans sourceKey)
#guard_full_output_values frozen_prekey includes [RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.split, RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner, RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled, RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published_prekey, RegistrationNativePlatformLorSourcePrekeyPublication.published_at]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey.frozen_prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrekey.frozen_prekey
