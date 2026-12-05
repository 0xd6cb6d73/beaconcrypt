-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
import BeaconcryptCore.Computational.RawCtxFreshChainCut
/-! Byte facts of the live forward-secrecy non-vacuity controls (S5). Under the fixture's byte-counter HMAC every derived 32-byte chain value is a constant word, and its byte is the first byte of its parent plus a fixed offset: plus 200 for the first initial half and for the record key, plus 101 for the second initial half and for the next chain. The next-chain and record-key steps are read through the actual 76-byte decoder of the source response (key bytes 0 to 31, chain bytes 32 to 63, as in `split_ratchet_kdf_output` of the Rust reference). The session root itself is arbitrary here: only its first byte enters the derived values, so the results hold for every recorded birth.

From these offsets the module decides freshness at the fixture positions. In both directions the sender's chain one position after the tested depth is not among the blocked values of the tested record, so a later read of it keeps the target fresh. The sender's chain at its position right after Finish (position 0 for the Beacon-to-Server direction, 1 for Server-to-Beacon) is an ancestor of the tested input; it is blocked and a read of it makes the target not fresh. The ancestor facts hold for every source primitive, the later facts are stated at the fixture primitives (decision D1). These are bookkeeping facts about the fixed control primitives, not security statements. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Witness Fresh)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (sendInput sendOrigin)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac testedDepth)
open RawCtxSourceChainHandles (Chain chainOf)
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request note)

/-- The fixture's source primitives: the source of the tagged control setup at the fixture tag and HMAC, as used by the witness's blocked list. -/
noncomputable abbrev fixtureSource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup fixtureTag fixtureHmac).source

/-- The sender's send counter right after Finish, before the warm-up: 0 for the Beacon, 1 for the Server peer. -/
def finishedDepth : Direction → Nat
  | .beaconToServer => 0
  | .serverToBeacon => 1

/-- The constant 32-byte chain value with every byte equal to `byte`. -/
def word (byte : UInt8) : RatchetChain := RawCtxFreshChainCut.concreteChain (List.Vector.replicate 32 byte)

/-- The first byte of a chain value. -/
def lead (chain : RatchetChain) : UInt8 := (PqxdhRefinement.absBytes chain.bytes).headD 0

/-- The first byte of a constant word is its byte. -/
theorem lead_word (byte : UInt8) : lead (word byte) = byte := by
  show (List.map PqxdhRefinement.absByte (List.map ProtocolComposition.concreteByte (List.replicate 32 byte))).headD 0 = byte
  rw [List.map_replicate, List.map_replicate, ProtocolComposition.absByte_concreteByte]
  rfl

private theorem toNat_ne {a b : UInt8} (different : a.toNat ≠ b.toNat) : a ≠ b :=
  fun same => different (congrArg UInt8.toNat same)

private theorem add_add (x a b : UInt8) : x + a + b = x + (a + b) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_add]
  omega

/-- The 64-byte block the fixture HMAC returns for a byte. -/
private def block (byte : UInt8) : PqxdhSecretInputKdf.HmacBlock :=
  ⟨List.replicate 32 (byte + 100) ++ List.replicate 32 (byte + 1), by simp⟩

private theorem block_nonzero (x : UInt8) : block x ≠ List.Vector.replicate 64 0 := by
  intro same
  have first := congrArg (fun v : List.Vector UInt8 64 => v.toList[0]!) same
  have second := congrArg (fun v : List.Vector UInt8 64 => v.toList[32]!) same
  change x + 100 = 0 at first
  change x + 1 = 0 at second
  have first' := congrArg UInt8.toNat first
  have second' := congrArg UInt8.toNat second
  simp only [UInt8.toNat_add] at first' second'
  have := x.toNat_lt
  simp at first' second'
  omega

private theorem eval_def (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    fixtureHmac.eval key message =
      block (if key = List.Vector.replicate 64 0 then message.headD 0 else key.toList.headD 0) := rfl

private theorem eval_zero (message : Pqxdh.Bytes) :
    fixtureHmac.eval (List.Vector.replicate 64 0) message = block (message.headD 0) := by
  rw [eval_def]
  exact congrArg block (ite_eq_left_of_eq_true _ _ (eq_self _))

private theorem eval_block (x : UInt8) (message : Pqxdh.Bytes) :
    fixtureHmac.eval (block x) message = block (x + 100) := by
  rw [eval_def]
  exact congrArg block ((ite_eq_right_of_eq_false _ _ (eq_false (block_nonzero x))).trans rfl)

private theorem block_toList (x : UInt8) :
    (block (x + 100)).toList = List.replicate 32 (x + 200) ++ List.replicate 32 (x + 101) := by
  show List.replicate 32 (x + 100 + 100) ++ List.replicate 32 (x + 100 + 1) = _
  rw [add_add, add_add]
  rfl

/-- The HKDF of the fixture HMAC: both Expand blocks are 32 bytes of the input's first byte plus 200 followed by 32 bytes of it plus 101. -/
theorem hkdf_control (input info : Pqxdh.Bytes) (length : Nat) :
    PqxdhHypothesisWitness.hkdfOf fixtureHmac input info length =
      (List.replicate 32 (input.headD 0 + 200) ++ List.replicate 32 (input.headD 0 + 101) ++
        (List.replicate 32 (input.headD 0 + 200) ++ List.replicate 32 (input.headD 0 + 101)) ++
          List.replicate length 0).take length := by
  simp only [PqxdhHypothesisWitness.hkdfOf, PqxdhSecretInputKdf.extract, PqxdhSecretInputKdf.zeroSalt, eval_zero,
    eval_block, block_toList]

private theorem chain_ext {left right : RatchetChain} (same : left.bytes.val = right.bytes.val) : left = right := by
  obtain ⟨⟨l, hl⟩⟩ := left
  obtain ⟨⟨r, hr⟩⟩ := right
  cases same
  rfl

private theorem word_bytes (byte : UInt8) :
    (word byte).bytes.val = List.replicate 32 (ProtocolComposition.concreteByte byte) :=
  List.map_replicate ..

/-- A root handle is its atom. -/
theorem root_chain (root : RatchetChain) : chainOf fixtureSource id (.root root) = root := rfl

/-- First initial half under the fixture HMAC: the constant word of the parent's first byte plus 200. -/
theorem initialFirst_word (parent : Chain RatchetChain) :
    chainOf fixtureSource id (.initialFirst parent) = word (lead (chainOf fixtureSource id parent) + 200) := by
  apply chain_ext
  rw [word_bytes]
  show List.map ProtocolComposition.concreteByte ((PqxdhHypothesisWitness.hkdfOf fixtureHmac
    (PqxdhRefinement.absBytes (chainOf fixtureSource id parent).bytes) Pqxdh.INFO_INIT 64).take 32) = _
  rw [hkdf_control]
  rfl

/-- Second initial half under the fixture HMAC: the constant word of the parent's first byte plus 101. -/
theorem initialSecond_word (parent : Chain RatchetChain) :
    chainOf fixtureSource id (.initialSecond parent) = word (lead (chainOf fixtureSource id parent) + 101) := by
  apply chain_ext
  rw [word_bytes]
  show List.map ProtocolComposition.concreteByte ((PqxdhHypothesisWitness.hkdfOf fixtureHmac
    (PqxdhRefinement.absBytes (chainOf fixtureSource id parent).bytes) Pqxdh.INFO_INIT 64).drop 32) = _
  rw [hkdf_control]
  rfl

private noncomputable def output (parent : Chain RatchetChain) : PqxdhFullSecretInputKdf.FullOutput :=
  ⟨PqxdhHypothesisWitness.hkdfOf fixtureHmac (PqxdhRefinement.absBytes (chainOf fixtureSource id parent).bytes)
    (PqxdhRefinement.absBytes ratchet.SYM_RATCHET_INFO) 76, PqxdhHypothesisWitness.hkdfOf_length _ _ _ _⟩

private theorem response_full (parent : Chain RatchetChain) :
    RawCtxSourceHkdf.response fixtureSource.crypto (RawCtxChainSend.nativeRequest (chainOf fixtureSource id parent)) =
      RawCtxKdfRequestTable.fullResponse (output parent) := rfl

/-- Ratchet step under the fixture HMAC, read through the actual 76-byte decoder (chain bytes 32 to 63): the constant word of the parent's first byte plus 101. -/
theorem next_word (parent : Chain RatchetChain) :
    chainOf fixtureSource id (.next parent) = word (lead (chainOf fixtureSource id parent) + 101) := by
  show (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response fixtureSource.crypto
    (RawCtxChainSend.nativeRequest (chainOf fixtureSource id parent)))).1 = _
  rw [response_full, RawCtxFreshChainCut.decoded_parts]
  apply chain_ext
  rw [word_bytes]
  show List.map ProtocolComposition.concreteByte (((output parent).toList.drop 32).take 32) = _
  show List.map ProtocolComposition.concreteByte (((PqxdhHypothesisWitness.hkdfOf fixtureHmac
    (PqxdhRefinement.absBytes (chainOf fixtureSource id parent).bytes)
      (PqxdhRefinement.absBytes ratchet.SYM_RATCHET_INFO) 76).drop 32).take 32) = _
  rw [hkdf_control]
  rfl

/-- Record key under the fixture HMAC, read through the actual 76-byte decoder (key bytes 0 to 31): the constant word of the parent's first byte plus 200. -/
theorem first_word (parent : Chain RatchetChain) :
    chainOf fixtureSource id (.first parent) = word (lead (chainOf fixtureSource id parent) + 200) := by
  show (⟨(RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response fixtureSource.crypto
    (RawCtxChainSend.nativeRequest (chainOf fixtureSource id parent)))).2.key.bytes⟩ : RatchetChain) = _
  rw [response_full, RawCtxFreshChainCut.decoded_parts]
  apply chain_ext
  rw [word_bytes]
  show List.map ProtocolComposition.concreteByte (((PqxdhHypothesisWitness.hkdfOf fixtureHmac
    (PqxdhRefinement.absBytes (chainOf fixtureSource id parent).bytes)
      (PqxdhRefinement.absBytes ratchet.SYM_RATCHET_INFO) 76).take 32)) = _
  rw [hkdf_control]
  rfl

/-- The byte offset of a birth's sending origin: 200 for a Server birth (first initial half), 101 for a Beacon birth (second initial half). -/
def originOffset : Birth → UInt8
  | .server _ _ => 200
  | .beacon _ _ => 101

private theorem originOffset_cases (birth : Birth) : originOffset birth = 200 ∨ originOffset birth = 101 := by
  cases birth
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sending origin of a birth is the constant word of the root's first byte plus the origin offset. -/
theorem origin_word (birth : Birth) :
    chainOf fixtureSource id (sendOrigin birth) = word (lead birth.root + originOffset birth) := by
  cases birth
  · exact initialFirst_word _
  · exact initialSecond_word _

/-- The sending chain one position further is the constant word of the previous chain's first byte plus 101. -/
theorem input_succ (birth : Birth) (position : Nat) :
    chainOf fixtureSource id (sendInput birth (position + 1)) =
      word (lead (chainOf fixtureSource id (sendInput birth position)) + 101) :=
  next_word _

private theorem origin_lineage (birth : Birth) :
    (RawCtxLiveLineage.lineage (sendOrigin birth)).map (chainOf fixtureSource id) =
      [word (lead birth.root + originOffset birth), birth.root] := by
  rw [← origin_word]
  cases birth <;> rfl

private theorem lineage_input (birth : Birth) (position : Nat) :
    (RawCtxLiveLineage.lineage (sendInput birth (position + 1))).map (chainOf fixtureSource id) =
      chainOf fixtureSource id (sendInput birth (position + 1)) ::
        (RawCtxLiveLineage.lineage (sendInput birth position)).map (chainOf fixtureSource id) := rfl

private theorem lineage_zero (birth : Birth) :
    (RawCtxLiveLineage.lineage (sendInput birth 0)).map (chainOf fixtureSource id) =
      [word (lead birth.root + originOffset birth), birth.root] :=
  origin_lineage birth

private theorem blocked_eq (birth : Birth) (position : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked fixtureSource birth position =
      chainOf fixtureSource id (.first (sendInput birth position)) ::
        ((RawCtxLiveLineage.lineage (sendInput birth position)).map (chainOf fixtureSource id) ++
          [word (lead birth.root + 200), word (lead birth.root + 101)]) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked, RawCtxLiveLineage.forbidden,
    RawCtxLiveLineage.lineage, List.map_cons, List.cons_append, initialFirst_word, initialSecond_word, root_chain]

private theorem word_ne_root {root : RatchetChain} {byte : UInt8} (different : byte ≠ lead root) : word byte ≠ root :=
  fun same => different (by rw [← same, lead_word])

private theorem word_ne {left right : UInt8} (different : left ≠ right) : word left ≠ word right :=
  fun same => different (by rw [← lead_word left, same, lead_word])

/-- The sending chain at position 0 is the origin word. -/
theorem input_zero (birth : Birth) :
    chainOf fixtureSource id (sendInput birth 0) = word (lead birth.root + originOffset birth) :=
  origin_word birth

/-- Later control at the fixture primitives: for every recorded birth, in both directions, the sender's chain one position after the tested depth is not a blocked value of the tested record. -/
theorem later_not_blocked (d : Direction) (birth : Birth) :
    chainOf fixtureSource id (sendInput birth (testedDepth d + 1)) ∉
      RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked fixtureSource birth (testedDepth d) := by
  have bound := (lead birth.root).toNat_lt
  have offset := originOffset_cases birth
  cases d <;>
    simp only [testedDepth, blocked_eq, lineage_input, lineage_zero, first_word, input_succ, input_zero, lead_word,
      List.mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, or_false, not_or] <;>
    (repeat' apply And.intro) <;>
    first
      | refine word_ne (toNat_ne ?_)
      | refine word_ne_root (toNat_ne ?_)
  all_goals (rcases offset with same | same <;> (simp [UInt8.toNat_add, same]) <;> omega)

/-- Ancestor control for every source primitive: the sender's chain at its post-Finish position is in the source lineage of the tested input. -/
theorem ancestor_lineage (d : Direction) (birth : Birth) :
    sendInput birth (finishedDepth d) ∈ RawCtxLiveLineage.lineage (sendInput birth (testedDepth d)) :=
  RawCtxSourceLineagePositions.earlier_mem _ _ _ (by cases d <;> decide)

/-- Ancestor control for every source primitive: the sender's chain at its post-Finish position is a blocked value of the tested record. -/
theorem ancestor_blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (d : Direction) (birth : Birth) :
    chainOf crypto id (sendInput birth (finishedDepth d)) ∈
      RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked crypto birth (testedDepth d) :=
  RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset crypto birth (testedDepth d)
    (RawCtxLiveLineage.ancestor_forbidden crypto id _ _ (ancestor_lineage d birth))

/-- Ancestor freshness control for every source primitive: once a witness blocks the tested record's values, a read that returned the sender's post-Finish chain makes the target not fresh, whatever request produced it and whatever came before. -/
theorem ancestor_read_not_fresh {source : RegistrationNativeMldsa.Source} {KemSK : Type} {budget : PqxdhDeploymentInterface.Budget}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (d : Direction) (birth : Birth) (w : Witness budget)
    (covers : w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked crypto birth (testedDepth d))
    (h : History source KemSK) (request : Request) :
    ¬ Fresh w (note request (some (.chain (chainOf crypto id (sendInput birth (finishedDepth d))))) h) :=
  RegistrationNativePlatformPublicAdapterLiveFsEventControls.ancestor_read_not_fresh crypto id _ _ (ancestor_lineage d birth) w
    (covers ▸ RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset crypto birth (testedDepth d)) h request

/-- Later freshness control at the fixture primitives: once a witness blocks exactly the tested record's values, a read of a send chain that returned the sender's chain one position after the tested depth keeps freshness unchanged. -/
theorem later_read_fresh {source : RegistrationNativeMldsa.Source} {KemSK : Type} {budget : PqxdhDeploymentInterface.Budget}
    (d : Direction) (birth : Birth) (w : Witness budget)
    (covers : w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked fixtureSource birth (testedDepth d))
    (h : History source KemSK) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) :
    Fresh w (note (.sendChain owner) (some (.chain (chainOf fixtureSource id (sendInput birth (testedDepth d + 1))))) h) ↔
      Fresh w h := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsEventControls.later_chain_fresh w h owner _ (Or.inl rfl), covers]
  exact and_iff_left (later_not_blocked d birth)


/-- Freshness reads only the recorded observations of a history, not its clock. -/
theorem fresh_observations {source : RegistrationNativeMldsa.Source} {KemSK : Type} {budget : PqxdhDeploymentInterface.Budget}
    (w : Witness budget) (left right : History source KemSK) (same : left.observations = right.observations) :
    Fresh w left ↔ Fresh w right := by
  obtain ⟨leftPosition, leftObservations⟩ := left
  obtain ⟨rightPosition, rightObservations⟩ := right
  cases same
  exact Iff.rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.lead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.lead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.lead_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.lead_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.hkdf_control' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.hkdf_control

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.root_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.root_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.initialFirst_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.initialFirst_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.initialSecond_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.initialSecond_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.next_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.next_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.first_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.first_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.originOffset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.originOffset

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.origin_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.origin_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.input_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.input_succ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.input_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.input_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_not_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_not_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_read_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_read_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fresh_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fresh_observations
