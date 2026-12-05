-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness
/-! Authentication authority is selected from actual source credentials, retaining every matching Ed public-key alias. The immutable cold Server ML credential remains available; Beacon owners no longer carry an ML credential. These are private freshness descriptors, not facts granted to the attacker or executable primitive-client state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities
variable {source : RegistrationNativeMldsa.Source} {n : Nat} {I KemSK : Type} {base : OracleSpec I}

/-- Actual source identity seeds are retained by occurrence; no public-key injectivity or chosen owner is used. -/
def seeds (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (current : RegistrationNativeExperiment.State n KemSK source) :
    List PqxdhJointIdentity.IdentitySeed := created.seed :: current.beacons.map (fun owner => owner.identitySeed)

/-- The Server credential is the only ML signing credential retained by the source. -/
def credentials (credential : RegistrationNativeMldsa.Credential source) (_current : RegistrationNativeExperiment.State n KemSK source) :
    List (RegistrationNativeMldsa.Credential source) := [credential]

open Classical in
noncomputable def ed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (current : RegistrationNativeExperiment.State n KemSK source)
    (publicKey : Std.Array U8 32#usize) : List PqxdhJointIdentity.IdentitySeed :=
  (seeds created current).filter (fun seed => decide (PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys seed).ed25519 = publicKey))

open Classical in
noncomputable def ml (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source) (publicKey : Std.Array U8 1952#usize) : List source.SigningKey :=
  ((credentials credential current).filter (fun actual => decide (actual.publicKey = publicKey))).map (fun actual => actual.secret)

/-- Every matching actual Ed seed, including a public-key collision at another occurrence, participates in authentication freshness. -/
theorem ed_iff (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (current : RegistrationNativeExperiment.State n KemSK source)
    (publicKey : Std.Array U8 32#usize) (seed : PqxdhJointIdentity.IdentitySeed) :
    seed ∈ ed setup created current publicKey ↔ seed ∈ seeds created current ∧
      PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys seed).ed25519 = publicKey := by
  classical
  simp only [ed, List.mem_filter, decide_eq_true_eq]

/-- Every matching actual opaque ML secret participates; neither public keys nor secret handles are assumed distinct. -/
theorem ml_iff (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source) (publicKey : Std.Array U8 1952#usize) (secret : source.SigningKey) :
    secret ∈ ml credential current publicKey ↔ ∃ actual ∈ credentials credential current,
      actual.publicKey = publicKey ∧ actual.secret = secret := by
  classical
  simp only [ml, List.mem_map, List.mem_filter, decide_eq_true_eq]
  aesop

/-- Every actual Beacon occurrence with a matching accepted identity supplies its own signing seed; another matching owner is retained as well. -/
theorem beacon_ed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (current : RegistrationNativeExperiment.State n KemSK source)
    (publicKey : Std.Array U8 32#usize) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (present : owner ∈ current.beacons)
    (matching : PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519 = publicKey) :
    owner.identitySeed ∈ ed setup created current publicKey :=
  (ed_iff setup created current publicKey owner.identitySeed).mpr
    ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨owner, present, rfl⟩), matching⟩

/-- The current Beacon Init packet contains no ML public key. -/
def packetMl (_receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt) :
    Option (Std.Array U8 1952#usize) := none

/-- The actual initial target fixes its authentication time/root from the frozen receipt and derives every authority from the private frozen source inventory. No caller authority list or exact-publication requirement is introduced. -/
noncomputable def initial (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source)
    (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Target source :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.initial receipt
    (ed setup created current receipt.registration.agreement.pending.beacon_identity_public_key)
    ((packetMl receipt).toList.flatMap (ml credential current))

/-- The private authority assignment preserves the exact original initial-record root and actual Accept ordinal, without needing successful Build or Finish. -/
theorem initial_descriptor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source)
    (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt) :
    (initial setup created credential current receipt).input = .initialFirst (.root receipt.registration.agreement.root) ∧
      (initial setup created credential current receipt).authenticated = receipt.callback := ⟨rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ed_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ml_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ml_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.beacon_ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.beacon_ed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor
