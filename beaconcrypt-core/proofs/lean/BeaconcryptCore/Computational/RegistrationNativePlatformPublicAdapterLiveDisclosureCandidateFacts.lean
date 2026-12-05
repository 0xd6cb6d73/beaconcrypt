-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory
/-! Finite executable known candidates use literal public buffers and successfully emitted read receipts. They never consume the hidden-valued source dependency graph or a semantic freshness decision. Every raw32/material44/root192/ciphertext1088 window is counted, including overlapping source-field aliases. The exact fixed public decoder contributes an explicit decoded-byte bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value normalize)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts (windows words decodedInit decodedResponse fromBytes readBytes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology (Receipt)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory (Entry emitHistory receipts)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- Exact-width windows are a filtered enumeration of actual public byte positions, so repetitions never increase their count. -/
theorem windows_bound (width : Nat) (bytes : Pqxdh.Bytes) : (windows width bytes).length ≤ bytes.length := by
  exact (List.length_filterMap_le _ _).trans_eq List.length_range

/-- The four relevant widths each contribute at most one candidate per actual byte position. -/
theorem words_bound (bytes : Pqxdh.Bytes) : (words (source := source) (KemSK := KemSK) bytes).length ≤ 4 * bytes.length := by
  have h32 := windows_bound 32 bytes
  have h44 := windows_bound 44 bytes
  have h192 := windows_bound 192 bytes
  have h1088 := windows_bound 1088 bytes
  simp only [words, List.length_append, List.length_map]
  omega

def bytesBill (buffers : List Pqxdh.Bytes) : Nat := (buffers.map List.length).sum

/-- Separate public fields retain their own actual lengths; no disjointness or alignment is required. -/
theorem buffers_bound (buffers : List Pqxdh.Bytes) :
    (buffers.flatMap (words (source := source) (KemSK := KemSK))).length ≤ 4 * bytesBill buffers := by
  induction buffers with
  | nil => simp only [List.flatMap_nil, List.length_nil, bytesBill, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.le_refl]
  | cons head tail ih =>
    simpa only [List.flatMap_cons, List.length_append, bytesBill, List.map_cons, List.sum_cons, Nat.mul_add] using
      Nat.add_le_add (words_bound (source := source) (KemSK := KemSK) head) ih

noncomputable def publicByteBill (wire : RegistrationNativeWire.Wire) (bytes : Pqxdh.Bytes) : Nat :=
  bytes.length + bytesBill ((RegistrationNativeWire.readInit wire bytes).toList.flatMap decodedInit) +
    bytesBill ((RegistrationNativeWire.readResponse wire bytes).toList.flatMap decodedResponse)

/-- Every parser output is computed only from its public input. At most one extra typed KEM ciphertext is added by a decoded response. -/
theorem public_bound (wire : RegistrationNativeWire.Wire) (bytes : Pqxdh.Bytes) :
    (fromBytes (source := source) (KemSK := KemSK) wire bytes).length ≤ 4 * publicByteBill wire bytes + 1 := by
  have raw := words_bound (source := source) (KemSK := KemSK) bytes
  cases initial : RegistrationNativeWire.readInit wire bytes with
  | none =>
    cases response : RegistrationNativeWire.readResponse wire bytes with
    | none =>
      simpa only [fromBytes, publicByteBill, initial, response, Option.toList_none, List.flatMap_nil,
        List.append_nil, bytesBill, List.map_nil, List.sum_nil, Nat.add_zero] using raw.trans (Nat.le_add_right _ 1)
    | some packet =>
      have fields := buffers_bound (source := source) (KemSK := KemSK) (decodedResponse packet)
      simp only [fromBytes, publicByteBill, initial, response, Option.toList_none, Option.toList_some,
        List.flatMap_nil, List.flatMap_singleton, List.append_nil,
        List.length_append, List.length_cons, bytesBill, List.map_nil, List.sum_nil, Nat.add_zero]
      unfold bytesBill at fields
      omega
  | some packet =>
    have fields := buffers_bound (source := source) (KemSK := KemSK) (decodedInit packet)
    cases response : RegistrationNativeWire.readResponse wire bytes with
    | none =>
      simp only [fromBytes, publicByteBill, initial, response, Option.toList_none, Option.toList_some,
        List.flatMap_nil, List.flatMap_singleton, List.append_nil, List.length_append, Nat.add_zero,
        bytesBill, List.map_nil, List.sum_nil]
      unfold bytesBill at fields
      omega
    | some reply =>
      have other := buffers_bound (source := source) (KemSK := KemSK) (decodedResponse reply)
      simp only [fromBytes, publicByteBill, initial, response, Option.toList_some, List.flatMap_singleton,
        List.length_append, List.length_cons]
      omega

/-- One successful read returns at most one byte buffer of at most192 bytes; opaque credentials are kept separately as exact atoms. -/
theorem read_bytes_bound (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)) :
    bytesBill (readBytes reply) ≤ 192 := by
  cases reply with
  | none => simp only [readBytes, bytesBill, List.map_nil, List.sum_nil]; omega
  | some secret => cases secret <;>
      simp only [readBytes, bytesBill, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, PqxdhRefinement.absBytes, List.length_map, List.Vector.toList_length,
        Array.length_eq, List.length_append] <;> decide

def readCandidates (receipt : Receipt source KemSK) : List (Value source KemSK) :=
  normalize receipt.reply ++ (readBytes receipt.reply).flatMap words

/-- A read contributes at most seven direct atoms and four candidates per returned byte, including nonaligned key/nonce and root-component aliases. -/
theorem read_bound (receipt : Receipt source KemSK) : (readCandidates receipt).length ≤ 775 := by
  have direct := RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize_bound receipt.reply
  have buffers := buffers_bound (source := source) (KemSK := KemSK) (readBytes receipt.reply)
  have bytes := read_bytes_bound receipt.reply
  simp only [readCandidates, List.length_append]
  omega

def emitted (tape : List (Entry source KemSK)) : Option (List (Value source KemSK)) :=
  (emitHistory tape).map (List.flatMap readCandidates)

/-- Successful candidate emission is independent of the selected key and gives the exact same literal interpreted read candidates for every mathematical key. -/
theorem emitted_exact (key : PqxdhSecretInputKdf.RootOutput) (tape : List (Entry source KemSK))
    (actual : List (Receipt source KemSK)) (success : emitHistory tape = some actual) :
    emitted tape = some ((receipts key tape).flatMap readCandidates) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.history_exact key tape actual success]
  simp only [emitted, success, Option.map_some]

/-- All successful returned values retain a finite linear candidate bill. -/
theorem reads_bound (history : List (Receipt source KemSK)) :
    (history.flatMap readCandidates).length ≤ 775 * history.length := by
  induction history with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons head tail ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] using
      Nat.add_le_add (read_bound head) ih

/-- Successful symbolic read emission preserves the number of actual source/API receipts. -/
theorem history_length (tape : List (Entry source KemSK)) (actual : List (Receipt source KemSK))
    (success : emitHistory tape = some actual) : actual.length = tape.length := by
  have same := congrArg List.length
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.history_exact
      (List.Vector.replicate 32 0) tape actual success)
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipts, List.length_map] using same.symm

/-- The stopped observer's finite emitted list is bounded using only its own retained tape length. -/
theorem emitted_bound (tape : List (Entry source KemSK)) (candidates : List (Value source KemSK))
    (success : emitted tape = some candidates) : candidates.length ≤ 775 * tape.length := by
  cases found : emitHistory tape with
  | none => simp only [emitted, found, Option.map_none] at success; cases success
  | some actual =>
    simp only [emitted, found, Option.map_some, Option.some.injEq] at success
    rw [← success, ← history_length tape actual found]
    exact reads_bound actual

noncomputable def publicBill (wire : RegistrationNativeWire.Wire) (buffers : List Pqxdh.Bytes) : Nat :=
  (buffers.map (fun bytes => 4 * publicByteBill wire bytes + 1)).sum

/-- Public decoding cost is charged separately for every literal buffer, including repetitions and both public alternatives. -/
theorem publics_bound (wire : RegistrationNativeWire.Wire) (buffers : List Pqxdh.Bytes) :
    (buffers.flatMap (fromBytes (source := source) (KemSK := KemSK) wire)).length ≤ publicBill wire buffers := by
  induction buffers with
  | nil => simp only [List.flatMap_nil, List.length_nil, publicBill, List.map_nil, List.sum_nil, Nat.le_refl]
  | cons head tail ih =>
    simpa only [List.flatMap_cons, List.length_append, publicBill, List.map_cons, List.sum_cons] using
      Nat.add_le_add (public_bound (source := source) (KemSK := KemSK) wire head) ih

def constantBuffers : List Pqxdh.Bytes :=
  [PqxdhRefinement.absBytes pqxdh.PQXDH_INFO,
    PqxdhRefinement.absBytes ratchet.INITIAL_RATCHET_INFO,
    PqxdhRefinement.absBytes ratchet.SYM_RATCHET_INFO]

/-- Public algorithm constants are available from ordinal zero, without any source-field disclosure. -/
def constants : List (Value source KemSK) :=
  [Value.bytes ⟨Std.Array.repeat 32#usize 0#u8⟩, Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩] ++
    constantBuffers.flatMap words

/-- All three actual fixed source HKDF labels are counted at their current full lengths. -/
theorem constant_bytes : bytesBill constantBuffers = 139 := by
  simp only [constantBuffers, bytesBill, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    PqxdhRefinement.absBytes, List.length_map, Array.length_eq]
  rfl

/-- Exact enumeration of the four operand widths in the current46/45/48-byte public labels. -/
private theorem fixed_label_windows :
    (words (source := source) (KemSK := KemSK) (PqxdhRefinement.absBytes pqxdh.PQXDH_INFO)).length = 18 ∧
    (words (source := source) (KemSK := KemSK) (PqxdhRefinement.absBytes ratchet.INITIAL_RATCHET_INFO)).length = 16 ∧
    (words (source := source) (KemSK := KemSK) (PqxdhRefinement.absBytes ratchet.SYM_RATCHET_INFO)).length = 22 := by
  simp only [words, List.length_append, List.length_map]
  unfold pqxdh.PQXDH_INFO ratchet.INITIAL_RATCHET_INFO ratchet.SYM_RATCHET_INFO
  decide

/-- The two raw32 constants and every current label window retain the original conservative350-candidate allowance. -/
theorem constants_bound : (constants (source := source) (KemSK := KemSK)).length ≤ 350 := by
  have initial := buffers_bound (source := source) (KemSK := KemSK)
    [PqxdhRefinement.absBytes ratchet.INITIAL_RATCHET_INFO]
  have initialBytes : bytesBill [PqxdhRefinement.absBytes ratchet.INITIAL_RATCHET_INFO] = 45 := by
    simp only [bytesBill, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      PqxdhRefinement.absBytes, List.length_map, Array.length_eq]
    rfl
  rw [initialBytes] at initial
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at initial
  have counts := fixed_label_windows (source := source) (KemSK := KemSK)
  simp only [constants, constantBuffers, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_cons, List.length_nil, counts.1, counts.2.2]
  omega

/-- The actual FF32 padding is known even when no observed public buffer or read includes it. -/
theorem ff_present : Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩ ∈ constants (source := source) (KemSK := KemSK) := by
  apply List.mem_append_left
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

noncomputable def observe (wire : RegistrationNativeWire.Wire) (buffers : List Pqxdh.Bytes)
    (tape : List (Entry source KemSK)) : Option (List (Value source KemSK)) :=
  (emitted tape).map fun known => constants ++ buffers.flatMap (fromBytes wire) ++ known

/-- The complete finite observer receives no hidden key, root, graph, freshness predicate or private source snapshot. -/
theorem observe_bound (wire : RegistrationNativeWire.Wire) (buffers : List Pqxdh.Bytes)
    (tape : List (Entry source KemSK)) (candidates : List (Value source KemSK))
    (success : observe wire buffers tape = some candidates) :
    candidates.length ≤ 350 + publicBill wire buffers + 775 * tape.length := by
  cases found : emitted tape with
  | none => simp only [observe, found, Option.map_none] at success; cases success
  | some reads =>
    simp only [observe, found, Option.map_some, Option.some.injEq] at success
    rw [← success, List.length_append, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add constants_bound (publics_bound wire buffers)) (emitted_bound tape reads found)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.windows_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.windows_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.words_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.words_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.buffers_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.buffers_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.public_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.public_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.read_bytes_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.read_bytes_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.read_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.read_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.emitted_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.emitted_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.reads_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.reads_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.history_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.history_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.emitted_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.emitted_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.publics_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.publics_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.observe_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.observe_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constant_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constant_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constants_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constants_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.ff_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.ff_present
