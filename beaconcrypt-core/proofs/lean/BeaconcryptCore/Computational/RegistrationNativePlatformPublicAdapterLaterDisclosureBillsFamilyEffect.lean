-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFamilyHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsCreateEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBundleEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptAdmin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBuildEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishAdmin
/-! Actual archival low callbacks carry the operational coin, shared-hash and administrative allowances derived from their concrete sources. The family preserves every raw parsing failure, source refusal and full incoming entry state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EffectKind effectKind)
open RegistrationNativePrimitiveCosts (coinCost)
open RegistrationNativePublicationCosts (hashCost)
open RegistrationNativeBuildCosts (adminCost)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The complete actual low-callback allowance, with operational coins and shared World effects kept as separate categories. -/
def LowEffectCost (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat) (kind : EffectKind) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Nat
  | .inl (.inl _) => coinCost 1 kind
  | .inl (.inr (.create _ _ _)) => coinCost (96 + qKeygen) kind + adminCost kind
  | .inl (.inr (.bundle _)) => coinCost (32 + qPacket) kind + hashCost kind + adminCost kind
  | .inl (.inr (.accept _)) => coinCost (qRegistration + (9 * (32 + qEncap) + 108)) kind + hashCost kind
  | .inl (.inr (.build _ _)) => coinCost (qPeer + 3 * qSign + 4 * qBytes + 3 * qPacket) kind + 5 * hashCost kind + 2 * adminCost kind
  | .inl (.inr (.finish _ _)) => coinCost 108 kind + 3 * hashCost kind + 3 * adminCost kind
  | .inl (.inr (.hash _)) => hashCost kind
  | _ => 0
private theorem hash_cost_eq (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    LowEffectCost qKeygen qPacket qRegistration qEncap qPeer qSign qBytes .hash query = LowHashCost query := by
  rcases query with (coin | command) | oversized
  · rfl
  · cases command <;> rfl
  · cases oversized <;> rfl
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (packetsBound : ∀ amount previous, ((reservePackets amount).run previous).IsTotalQueryBound qPacket)
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include keygenBound packetsBound in
private theorem quiet_nonhash (kind : EffectKind) (nonHash : kind ≠ .hash)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created selected pairs
      publicKey challenge writer query quiet).run before).IsQueryBoundP (fun query => effectKind query = kind)
      (LowEffectCost qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind query) := by
  rcases query with (coin | command) | oversized
  · cases kind <;> simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift,
      bind_pure_comp, LowEffectCost, coinCost, effectKind]
  · cases command with
    | create edPin mlPin keyId =>
      have bounded := quiet_create_effect setup checks representation created selected pairs publicKey challenge writer
        qKeygen keygenBound kind edPin mlPin keyId before
      cases kind <;> simpa [LowEffectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill,
        RegistrationNativeCreateCosts.preparedBill, RegistrationNativeCreateCosts.administrativeCost,
        coinCost, adminCost, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bounded
    | bundle owner =>
      have bounded := quiet_bundle_nonhash setup checks representation created selected pairs publicKey challenge reservePackets
        qPacket packetsBound kind nonHash owner before
      cases kind with
      | hash => contradiction
      | coin | administrative =>
        simpa [LowEffectCost, coinCost, hashCost, adminCost, RegistrationNativeCreateCosts.administrativeCost] using bounded
    | accept raw | build handle payload | finish owner raw => exact False.elim quiet
    | hmac key message => trivial
    | hash bytes =>
      cases kind <;> simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift,
        bind_pure_comp, LowEffectCost, hashCost, effectKind]
    | serverSend keyId plaintext | serverRaw raw | beaconSend owner plaintext | beaconRaw owner raw => trivial
  · cases oversized <;> trivial
private theorem hash_category : Hash (n := n) = (fun query => effectKind query = .hash) := by
  funext query
  cases query with
  | inl coin => simp [Hash, effectKind]
  | inr request => cases request <;> simp [Hash, effectKind]
variable [primitive : AdapterSealPrimitive.Operations]
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (originalSigning : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (reserveRegistration.run previous).IsTotalQueryBound qRegistration)
    (peerBound : ∀ previous, (reservePeer.run previous).IsTotalQueryBound qPeer)
    (bytesBound : ∀ amount previous, ((reserveBytes amount).run previous).IsTotalQueryBound qBytes)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P →
      RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n)) (exposed : Bool)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
include keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
/-- The complete actual low World callback family derives every effect category internally from the original individual primitive and sampler inputs, including all malformed packets and source refusals. -/
theorem family_effect (kind : EffectKind) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation
      created selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer
      erased helper hide exposed query).run before).IsQueryBoundP (fun query => effectKind query = kind)
      (LowEffectCost qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind query) := by
  by_cases selectedKind : kind = .hash
  · subst kind
    rw [hash_cost_eq]
    exact (isQueryBoundP_congr_pred (fun selected => (congrFun (hash_category (n := n)) selected).to_iff)).mp
      (family_hash setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide exposed query before)
  · have quietBound := quiet_nonhash (n := n) (source := source) setup checks representation created selected pairs publicKey challenge
      reservePackets qKeygen qPacket qRegistration qEncap qPeer qSign qBytes keygenBound packetsBound kind selectedKind
    rcases query with (coin | command) | oversized
    · exact quietBound (.inl (.inl coin)) trivial before
    · cases command with
      | create edPin mlPin keyId => exact quietBound (.inl (.inr (.create edPin mlPin keyId))) trivial before
      | bundle owner => exact quietBound (.inl (.inr (.bundle owner))) trivial before
      | accept raw =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family, LowEffectCost]
        split
        · trivial
        · simp only [StateT.run_map, isQueryBoundP_map_iff]
          cases kind with
          | hash => contradiction
          | coin =>
            exact accept_coins setup checks representation created.seed selected pairs publicKey challenge exposed
              setup.hmac setup.source.crypto source.verify reserveRegistration qEncap encapBound qRegistration registrationBound _ before
          | administrative =>
            exact accept_admin setup checks representation created.seed selected pairs publicKey challenge exposed
              setup.source setup.hmac setup.source.crypto source.verify reserveRegistration _ before
      | build handle payload =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
          StateT.run_map, isQueryBoundP_map_iff, LowEffectCost]
        exact build_effect (view := view) (failure := failure) (reserveBytes := reserveBytes)
          (reservePackets := reservePackets) (qSign := qSign) (qBytes := qBytes) (qPacket := qPacket)
          (bytesBound := bytesBound) (packetsBound := packetsBound) (qPeer := qPeer) (reservePeer := reservePeer)
          (peerBound := peerBound) (kind := kind) hide setup credential originalSigning erased setup.hmac handle _ before
      | finish owner raw =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
          StateT.run_map, isQueryBoundP_map_iff, LowEffectCost]
        cases kind with
        | hash => contradiction
        | coin => exact finish_coins hide setup setup.hmac selected pairs publicKey challenge exposed _ owner _ functional before
        | administrative => exact finish_admin hide setup setup.hmac selected pairs publicKey challenge exposed _ owner _ before
      | hmac key message => exact quietBound (.inl (.inr (.hmac key message))) trivial before
      | hash bytes => exact quietBound (.inl (.inr (.hash bytes))) trivial before
      | serverSend keyId plaintext => exact quietBound (.inl (.inr (.serverSend keyId plaintext))) trivial before
      | serverRaw raw => exact quietBound (.inl (.inr (.serverRaw raw))) trivial before
      | beaconSend owner plaintext => exact quietBound (.inl (.inr (.beaconSend owner plaintext))) trivial before
      | beaconRaw owner raw => exact quietBound (.inl (.inr (.beaconRaw owner raw))) trivial before
    · cases oversized with
      | serverSend keyId bytes over => exact quietBound (.inr (.serverSend keyId bytes over)) trivial before
      | beaconSend owner bytes over => exact quietBound (.inr (.beaconSend owner bytes over)) trivial before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LowEffectCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LowEffectCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.family_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.family_effect
