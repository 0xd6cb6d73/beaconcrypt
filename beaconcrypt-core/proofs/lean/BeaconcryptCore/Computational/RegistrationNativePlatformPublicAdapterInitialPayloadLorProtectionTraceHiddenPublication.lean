-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourcePublication
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceBornKey
/-! Frozen pre-Build public publication is transported through the same actual source writer and owner roster to the exact genuine reserved hidden-prefix KEM row, with no public-key injectivity or successful challenge response. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication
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

/-- The actual frozen accepted public candidate matches the exact reserved hidden-prefix KEM row of its picked owner, before any challenge-Build response succeeds. -/
theorem frozen_key (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before : State) (ownersEmpty : before.1.1.beacons = []) (keysEmpty : before.2.kem.1.keys = [])
    (result : (A × Monitor) × (RegistrationNativeLedger.State × State))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∃ raw candidate keys,
      PqxdhDeploymentTranscript.acceptOf (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix designation.before) designation.session = some raw ∧
      PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw = some candidate ∧
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto candidate = some keys ∧
      keys.2.pqKey = p.profile.publicKey := by
  obtain ⟨raw, candidate, keys, accepted, candidateFound, keysFound, _ownerBound, publishes, _minimal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner setup.source.crypto canonical budget designation t picked
  obtain ⟨published, publishedAt, _identity, publishedKey⟩ := publishes
  obtain ⟨publishedRaw, bundled, publishedRead⟩ := Option.bind_eq_some_iff.mp publishedAt
  have fullBundle := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled
    setup.source.crypto canonical serverKid bounds actualTyped bit work before result supported designation stored t.2.val publishedRaw bundled
  obtain ⟨owner, packet, ownerAt, packetRead, packetKey⟩ := RegistrationNativePlatformLorSourcePublication.original_bundle
    setup checks source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper reservePackets t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge native
    (fun state : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK => state.kem) input
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract setup canonical route sign p.seed p.scalar p.candidate t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge)
    serverKid bounds .P (compile bit work {}) before result supported t.2.val publishedRaw fullBundle
  rw [RegistrationNativeKemPublicTarget.candidate_read canonical publishedRaw packet packetRead, Option.some.injEq] at publishedRead
  have matched : keys.2.pqKey = owner.view.kemPublic := Option.some.inj
    (publishedKey.symm.trans ((congrArg PqxdhDeploymentTranscript.publishedPq publishedRead).symm.trans
      (RegistrationNativeKemPublicTarget.published_key packet owner.view.kemPublic packetKey)))
  obtain ⟨reserved, chosen, chosenAt, chosenPublic⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile.draw_selected setup budget t p drawn
  obtain ⟨pair, pairAt, _handle, ownerKey⟩ := RegistrationNativePlatformLorSourceBornKey.full_born_key
    setup checks wire source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper (RegistrationNativePlatformConcreteSource.writer reservePackets) t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge native
    (fun state : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK => state.kem) input
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract setup canonical route sign p.seed p.scalar p.candidate t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge)
    serverKid bounds .P (compile bit work {}) budget
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound budget bit work bounded {}) reserved
    before ownersEmpty keysEmpty result supported t.2.val owner ownerAt
  exact ⟨raw, candidate, keys, accepted, candidateFound, keysFound,
    matched.trans (ownerKey.trans ((congrArg Prod.fst (Option.some.inj (pairAt.symm.trans chosenAt))).trans chosenPublic))⟩
#guard_full_output_values frozen_key includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner, RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled, RegistrationNativePlatformLorSourcePublication.original_bundle, RegistrationNativePlatformLorSourceBornKey.full_born_key, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile.draw_selected, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication.frozen_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPublication.frozen_key
