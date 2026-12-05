-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers
/-! Original record-profile public facts are constructed only from exact high query/reply receipts. They preserve public Finish plaintext and mode-O raw plaintext, both public test alternatives, actual source availability clocks and finite public decoding bills. Actual live-read atoms are supplied separately by successful key-free read emission, so selected unknown reads do not enter this public buffer function. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value)
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript (Entry Receipt)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers (inputs outputs)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts (fromBytes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts (publicBill publics_bound)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {mode : PqxdhDeploymentInterface.Mode}

def buffers (entry : Entry source KemSK mode) : List Pqxdh.Bytes :=
  inputs mode entry.query ++ outputs mode entry.query entry.reply

noncomputable def receipt (wire : RegistrationNativeWire.Wire) (item : Receipt source KemSK mode) : List (Timed (Value source KemSK)) :=
  ((inputs mode item.entry.query).flatMap (fromBytes wire)).map (Timed.mk item.opened) ++
    ((outputs mode item.entry.query item.entry.reply).flatMap (fromBytes wire)).map (Timed.mk item.closed)

noncomputable def history (wire : RegistrationNativeWire.Wire) (items : List (Receipt source KemSK mode)) : List (Timed (Value source KemSK)) :=
  items.flatMap (receipt wire)

/-- Actual public inputs are available at the original source opening ordinal, without a private low operand or snapshot. -/
theorem input_present (wire : RegistrationNativeWire.Wire) (item : Receipt source KemSK mode)
    (bytes : Pqxdh.Bytes) (given : bytes ∈ inputs mode item.entry.query) (value : Value source KemSK)
    (known : value ∈ fromBytes wire bytes) :
    (⟨item.opened, value⟩ : Timed _) ∈ receipt wire item := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨value, List.mem_flatMap.mpr ⟨bytes, given, known⟩, rfl⟩)

/-- Every original visible reply enters the public knowledge pool at that same source closing ordinal. -/
theorem output_present (wire : RegistrationNativeWire.Wire) (item : Receipt source KemSK mode)
    (bytes : Pqxdh.Bytes) (given : bytes ∈ outputs mode item.entry.query item.entry.reply) (value : Value source KemSK)
    (known : value ∈ fromBytes wire bytes) :
    (⟨item.closed, value⟩ : Timed _) ∈ receipt wire item := by
  exact List.mem_append_right _ (List.mem_map.mpr ⟨value, List.mem_flatMap.mpr ⟨bytes, given, known⟩, rfl⟩)

/-- Later ordinary callbacks retain all earlier public facts and their same-run source clocks. -/
theorem history_append (wire : RegistrationNativeWire.Wire) (first later : List (Receipt source KemSK mode)) :
    history wire (first ++ later) = history wire first ++ history wire later := List.flatMap_append

/-- Removing availability timestamps changes no counted candidate. -/
theorem receipt_length (wire : RegistrationNativeWire.Wire) (item : Receipt source KemSK mode) :
    (receipt wire item).length = ((buffers item.entry).flatMap (fromBytes (source := source) (KemSK := KemSK) wire)).length := by
  simp only [receipt, buffers, List.length_append, List.length_map, List.flatMap_append]

/-- The original public receipt has its exact literal buffer/decoded-field candidate bill. -/
theorem receipt_bound (wire : RegistrationNativeWire.Wire) (item : Receipt source KemSK mode) :
    (receipt wire item).length ≤ publicBill wire (buffers item.entry) := by
  rw [receipt_length]
  exact publics_bound wire (buffers item.entry)

/-- Successful original Finish application bytes remain public even in mode P. -/
theorem finish_buffers (owner : Nat) (raw : Slice U8) (reply : Option Pqxdh.Bytes) :
    buffers (source := source) (KemSK := KemSK) (mode := .P)
      ⟨.inl (.inl (.inr (.finish owner raw))), reply⟩ = [TranscriptAuthParts.absSlice raw] ++ reply.toList := rfl

/-- Test inputs contain both alternatives; they never use the selected lower source plaintext as a public fact. -/
theorem test_buffers (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) :
    buffers (source := source) (KemSK := KemSK) (mode := .P) ⟨.inl (.inr (.test handle left right)), reply⟩ =
      [TranscriptAuthParts.absSlice left, TranscriptAuthParts.absSlice right] ++ reply.toList.map (·.ciphertext) := rfl

def publicBuffers (items : List (Receipt source KemSK mode)) : List Pqxdh.Bytes :=
  items.flatMap (fun item => buffers item.entry)

noncomputable def candidates (wire : RegistrationNativeWire.Wire) (items : List (Receipt source KemSK mode))
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.Entry source KemSK)) :
    Option (List (Value source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.observe wire (publicBuffers items) reads

/-- The actual original public tape and successfully emitted live reads have the complete fixed/public/read candidate bill. -/
theorem candidates_bound (wire : RegistrationNativeWire.Wire) (items : List (Receipt source KemSK mode))
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.Entry source KemSK))
    (known : List (Value source KemSK)) (emitted : candidates wire items reads = some known) :
    known.length ≤ 350 + publicBill wire (publicBuffers items) + 775 * reads.length :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.observe_bound wire (publicBuffers items) reads known emitted

/-- The semantic timed pool contains the same executable fixed constants from source ordinal zero. -/
def constants : List (Timed (Value source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constants.map (Timed.mk 0)

noncomputable def startup (publication : RegistrationNativeExperiment.Public) : List (Timed (Value source KemSK)) :=
  constants ++ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.startup publication

noncomputable def facts (wire : RegistrationNativeWire.Wire) (publication : RegistrationNativeExperiment.Public)
    (items : List (Receipt source KemSK mode))
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)) :
    List (Timed (Value source KemSK)) :=
  startup publication ++ history wire items ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readFacts reads

/-- Padding requires no reveal or matching public-buffer occurrence, even in the semantic reconstruction graph. -/
theorem ff_known (wire : RegistrationNativeWire.Wire) (publication : RegistrationNativeExperiment.Public)
    (items : List (Receipt source KemSK mode))
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)) :
    (⟨0, Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩⟩ : Timed _) ∈ facts wire publication items reads := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨_, RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.ff_present, rfl⟩

/-- All source-label constants have the same explicit finite executable-candidate allowance in the timed graph. -/
theorem constants_bound : (constants (source := source) (KemSK := KemSK)).length ≤ 350 := by
  simpa only [constants, List.length_map] using
    RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constants_bound (source := source) (KemSK := KemSK)

/-- Timestamped public recovery candidates have the same literal full-buffer count as the executable observer. -/
theorem history_length (wire : RegistrationNativeWire.Wire) (items : List (Receipt source KemSK mode)) :
    (history wire items).length = ((publicBuffers items).flatMap (fromBytes (source := source) (KemSK := KemSK) wire)).length := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [history, publicBuffers, List.flatMap_cons, List.length_append, List.flatMap_append]
    rw [receipt_length]
    exact congrArg (Nat.add _) ih

/-- Every original public disclosure window is charged at its actual buffer lengths. -/
theorem history_bound (wire : RegistrationNativeWire.Wire) (items : List (Receipt source KemSK mode)) :
    (history wire items).length ≤ publicBill wire (publicBuffers items) := by
  rw [history_length]
  exact publics_bound wire (publicBuffers items)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.input_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.input_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.output_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.output_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.receipt_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.receipt_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.receipt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.receipt_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.finish_buffers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.finish_buffers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.test_buffers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.test_buffers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.candidates_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.candidates_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.ff_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.ff_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.constants_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.constants_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.history_bound
