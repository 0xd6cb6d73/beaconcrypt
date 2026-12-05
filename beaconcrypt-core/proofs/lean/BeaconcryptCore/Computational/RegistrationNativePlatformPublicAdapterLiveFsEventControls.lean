-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents

/-! Event-level controls for the live forward-secrecy record events. They check that the freshness and eligibility predicates of `LiveFsEvents` reject exactly the disclosures the claim forbids and keep the permitted ones. A read of an ancestor chain of the tested record, or of the tested message key as skipped material, makes the target not fresh under any owner or field name. A later chain read keeps freshness exactly when its bytes are not blocked. A read that returned the target Beacon's KEM secret, or the root or root input of a linked Server token, makes the target not fresh. Reads of identity seeds, ML-DSA signing keys, DH secrets and other owners' KEM secrets leave the structural clause untouched; only the byte-alias check applies to their replies, and ML-DSA and KEM replies carry no byte values at all. Rejected reads never change freshness, and an earlier disclosure is never forgotten. On the ledger side, the actual secrecy-ledger callback sets the admitted-test counter to one at the first admitted test and increases it at every further admitted test, so a run with a second admitted test is ineligible for every target, also on the same session. These are bookkeeping facts about the event definitions and the original ledger callback, not security statements. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
open RegistrationNativePlatformPublicAdapterLiveFsEvents
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note IdentityOwner RecordOwner BeaconField)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (recordValues)
open PqxdhDeploymentInterface (Budget)
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Log Reader Response : Type} {budget : Budget}

private theorem freshValues_singleton (blocked : List ratchet.RatchetChain) (value : ratchet.RatchetChain) :
    RawCtxLiveLineage.FreshValues blocked [value] ↔ value ∉ blocked := by
  simp only [RawCtxLiveLineage.FreshValues, List.mem_singleton]
  constructor
  · exact fun fresh present => fresh value present rfl
  · rintro absent other present rfl
    exact absent present

/-- A reply that carries no byte value and comes from an allowed address keeps freshness unchanged. -/
private theorem silent_allowed (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) (allowed : Allowed w request) (silent : recordValues reply = []) :
    Fresh w (note request reply h) ↔ Fresh w h := by
  rw [fresh_note, silent]
  exact ⟨fun fresh => fresh.1, fun fresh => ⟨fresh, fun _ => allowed, fun _ _ absent => by simp at absent⟩⟩

/-- A reply with one byte value from an allowed address keeps freshness exactly when that value is not blocked. -/
private theorem single_allowed (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) (value : ratchet.RatchetChain) (allowed : Allowed w request)
    (single : recordValues reply = [value]) :
    Fresh w (note request reply h) ↔ Fresh w h ∧ value ∉ w.blocked := by
  rw [fresh_note, single, freshValues_singleton]
  exact ⟨fun fresh => ⟨fresh.1, fresh.2.2⟩, fun fresh => ⟨fresh.1, fun _ => allowed, fresh.2⟩⟩

/-- Ancestor control: a read returning any ancestor chain of the tested record input is not fresh, whatever request produced it, once the witness blocks the source lineage of that input. -/
theorem ancestor_read_not_fresh {Atom : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (roots : Atom → ratchet.RatchetChain) (input ancestor : RawCtxSourceChainHandles.Chain Atom)
    (present : ancestor ∈ RawCtxLiveLineage.lineage input) (w : Witness budget)
    (covers : RawCtxLiveLineage.forbidden crypto roots input ⊆ w.blocked) (h : History source KemSK)
    (request : Request) :
    ¬ Fresh w (note request (some (.chain (RawCtxSourceChainHandles.chainOf crypto roots ancestor))) h) := by
  rw [fresh_note]
  rintro ⟨-, -, bytes⟩
  exact bytes _ (covers (RawCtxLiveLineage.ancestor_forbidden crypto roots input ancestor present))
    (List.mem_singleton_self _)

/-- Skipped-key control: a read returning the tested record's message key as skipped material is not fresh, whatever request produced it. -/
theorem target_material_read_not_fresh {Atom : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (roots : Atom → ratchet.RatchetChain) (input : RawCtxSourceChainHandles.Chain Atom) (w : Witness budget)
    (covers : RawCtxLiveLineage.forbidden crypto roots input ⊆ w.blocked) (h : History source KemSK)
    (request : Request) :
    ¬ Fresh w (note request (some (.material (RawCtxSourceChainHandles.materialOf crypto roots input))) h) := by
  rw [fresh_note]
  rintro ⟨-, -, bytes⟩
  exact bytes _ (covers (RawCtxLiveLineage.material_key_forbidden crypto roots input)) (List.mem_singleton_self _)

/-- Later-chain control: a current send or receive chain read keeps freshness exactly when its bytes are not blocked. -/
theorem later_chain_fresh (w : Witness budget) (h : History source KemSK) (owner : RecordOwner) (request : Request)
    (chain : request = .sendChain owner ∨ request = .receiveChain owner) (value : ratchet.RatchetChain) :
    Fresh w (note request (some (.chain value)) h) ↔ Fresh w h ∧ value ∉ w.blocked := by
  apply single_allowed _ _ _ _ _ _ rfl
  rcases chain with rfl | rfl <;> exact ⟨by simp, fun _ _ => ⟨by simp, by simp⟩⟩

/-- KEM control: a read that returned the target Beacon's KEM secret is not fresh. -/
theorem kem_read_not_fresh (w : Witness budget) (h : History source KemSK) (secret : Secret source KemSK) :
    ¬ Fresh w (note (.beacon w.owner .kem) (some secret) h) := by
  rw [fresh_note]
  rintro ⟨-, allowed, -⟩
  exact (allowed rfl).1 rfl

/-- Token control: a read that returned the root of a linked Server token is not fresh. -/
theorem token_root_read_not_fresh (w : Witness budget) (h : History source KemSK) (session : Nat)
    (linked : session ∈ w.tokens) (secret : Secret source KemSK) :
    ¬ Fresh w (note (.tokenRoot session) (some secret) h) := by
  rw [fresh_note]
  rintro ⟨-, allowed, -⟩
  exact ((allowed rfl).2 session linked).1 rfl

/-- Token control: a read that returned the root input of a linked Server token is not fresh. -/
theorem token_input_read_not_fresh (w : Witness budget) (h : History source KemSK) (session : Nat)
    (linked : session ∈ w.tokens) (secret : Secret source KemSK) :
    ¬ Fresh w (note (.tokenInput session) (some secret) h) := by
  rw [fresh_note]
  rintro ⟨-, allowed, -⟩
  exact ((allowed rfl).2 session linked).2 rfl

/-- Identity reads never touch the structural clause, whatever they return. -/
theorem identity_read_structFresh (w : Witness budget) (h : History source KemSK) (owner : IdentityOwner)
    (reply : Option (Secret source KemSK)) :
    StructFresh w (note (.identity owner) reply h) ↔ StructFresh w h := by
  rw [structFresh_note]
  exact ⟨fun fresh => fresh.1, fun fresh => ⟨fresh, fun _ => ⟨by simp, fun _ _ => ⟨by simp, by simp⟩⟩⟩⟩

/-- ML-DSA reads never touch the structural clause, whatever they return. -/
theorem mldsa_read_structFresh (w : Witness budget) (h : History source KemSK) (owner : IdentityOwner)
    (reply : Option (Secret source KemSK)) :
    StructFresh w (note (.mldsa owner) reply h) ↔ StructFresh w h := by
  rw [structFresh_note]
  exact ⟨fun fresh => fresh.1, fun fresh => ⟨fresh, fun _ => ⟨by simp, fun _ _ => ⟨by simp, by simp⟩⟩⟩⟩

/-- Identity control: an identity-seed read keeps freshness except for a byte alias of a blocked value. -/
theorem identity_read_fresh (w : Witness budget) (h : History source KemSK) (owner : IdentityOwner)
    (seed : PqxdhJointIdentity.IdentitySeed) :
    Fresh w (note (.identity owner) (some (.identity seed)) h) ↔
      Fresh w h ∧ (⟨PqxdhRootTableInitialization.rootArray seed⟩ : ratchet.RatchetChain) ∉ w.blocked :=
  single_allowed _ _ _ _ _ ⟨by simp, fun _ _ => ⟨by simp, by simp⟩⟩ rfl

/-- ML-DSA control: an ML-DSA signing-key read keeps freshness unchanged. -/
theorem mldsa_read_fresh (w : Witness budget) (h : History source KemSK) (owner : IdentityOwner)
    (secret : source.SigningKey) :
    Fresh w (note (.mldsa owner) (some (.mldsa secret)) h) ↔ Fresh w h :=
  silent_allowed _ _ _ _ ⟨by simp, fun _ _ => ⟨by simp, by simp⟩⟩ rfl

/-- DH control: a Beacon prekey or one-time scalar read keeps freshness except for a byte alias of a blocked value. -/
theorem dh_read_fresh (w : Witness budget) (h : History source KemSK) (index : Nat) (field : BeaconField)
    (classical : field ≠ .kem) (scalar : PqxdhJointGapDh.ScalarBytes) :
    Fresh w (note (.beacon index field) (some (.dh scalar)) h) ↔
      Fresh w h ∧ (⟨PqxdhRootTableInitialization.rootArray scalar⟩ : ratchet.RatchetChain) ∉ w.blocked :=
  single_allowed _ _ _ _ _ ⟨by simp [classical], fun _ _ => ⟨by simp, by simp⟩⟩ rfl

/-- Other-owner control: a KEM secret read of another Beacon owner keeps freshness unchanged. -/
theorem other_kem_read_fresh (w : Witness budget) (h : History source KemSK) (index : Nat) (other : index ≠ w.owner)
    (secret : KemSK) :
    Fresh w (note (.beacon index .kem) (some (.kem secret)) h) ↔ Fresh w h :=
  silent_allowed _ _ _ _ ⟨by simp [other], fun _ _ => ⟨by simp, by simp⟩⟩ rfl

/-- Rejection control: a read that returned nothing keeps freshness unchanged, at every address, including the target KEM and linked token addresses. -/
theorem rejected_read_fresh (w : Witness budget) (h : History source KemSK) (request : Request) :
    Fresh w (note request none h) ↔ Fresh w h := by
  rw [fresh_note]
  exact ⟨fun fresh => fresh.1, fun fresh => ⟨fresh, fun absurd => by simp at absurd,
    fun _ _ absent => by simp [recordValues] at absent⟩⟩

/-- Persistence control: freshness after a read implies freshness before it. -/
theorem fresh_before (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) (fresh : Fresh w (note request reply h)) : Fresh w h :=
  ((fresh_note w h request reply).mp fresh).1

/-- Persistence control: an earlier disclosure is never forgotten by later reads, rejections or field erasure. -/
theorem earlier_read_persists (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) (stale : ¬ Fresh w h) : ¬ Fresh w (note request reply h) :=
  fun fresh => stale (fresh_before w h request reply fresh)

/-- Single-test control: a ledger state that already admitted two or more tests is ineligible for every target. -/
theorem second_test_ineligible (witness : WitnessFn budget source KemSK Value Log)
    (filter : RegistrationNativeLorEvents.Filter Value) (τ : Target budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK)
    (session : PqxdhDeploymentSecrecy.TestState) (tested : value.2.ledger.test = some session)
    (second : 2 ≤ session.count) :
    eligibleAt witness filter τ value log h = false :=
  eligibleAt_count witness filter τ value log h session.count (by rw [tested]; rfl) (by omega)

/-- Single-test control: with two or more admitted tests both record events are false. -/
theorem second_test_record (witness : WitnessFn budget source KemSK Value Log)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK)
    (session : PqxdhDeploymentSecrecy.TestState) (tested : value.2.ledger.test = some session)
    (second : 2 ≤ session.count) :
    record witness filter guess winning value log h = false := by
  rw [record_eq]
  rcases witness value log h with _ | w
  · rfl
  · have ineligible := second_test_ineligible witness filter w.target value log h session tested second
    cases winning
    · exact ineligible
    · simp only [↓reduceIte]
      rw [Bool.eq_false_iff]
      intro won
      rw [winningAt_eligibleAt witness filter guess w.target value log h won] at ineligible
      cases ineligible

/-- Ledger control: the actual secrecy-ledger callback sets the admitted-test counter to one at the first admitted test. -/
theorem ledger_first_admitted (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (ledger : PqxdhDeploymentSecrecy.Ledger)
    (untested : ledger.test = none) (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (admissible : PqxdhDeploymentSecrecy.Admissible left right) :
    ∀ result ∈ support ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds
        (.inr (.test handle left right))).run ledger),
      result.2.test.map PqxdhDeploymentSecrecy.TestState.count = some 1 := by
  intro result present
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admissible, untested, ↓reduceIte] at present
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at present
  obtain ⟨_, _, _, _, rfl⟩ := present
  rfl

/-- Ledger control: every further admitted test increases the admitted-test counter, so it never returns to one. -/
theorem ledger_further_admitted (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (ledger : PqxdhDeploymentSecrecy.Ledger)
    (session : PqxdhDeploymentSecrecy.TestState) (tested : ledger.test = some session)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (admissible : PqxdhDeploymentSecrecy.Admissible left right)
    (same : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid ledger.transcript session.first handle) :
    ∀ result ∈ support ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds
        (.inr (.test handle left right))).run ledger),
      result.2.test.map PqxdhDeploymentSecrecy.TestState.count = some (session.count + 1) := by
  intro result present
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admissible, tested, same, ↓reduceIte] at present
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at present
  obtain ⟨_, _, rfl⟩ := present
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ancestor_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ancestor_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.target_material_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.target_material_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.later_chain_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.later_chain_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.kem_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.kem_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.token_root_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.token_root_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.token_input_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.token_input_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.identity_read_structFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.identity_read_structFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.mldsa_read_structFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.mldsa_read_structFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.identity_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.identity_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.mldsa_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.mldsa_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.dh_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.dh_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.other_kem_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.other_kem_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.rejected_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.rejected_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.fresh_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.fresh_before
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.earlier_read_persists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.earlier_read_persists
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_ineligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ledger_first_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ledger_first_admitted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ledger_further_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls.ledger_further_admitted
