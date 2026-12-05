-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
/-! Public parser-prefix algebra retains failed parsed attempts and the first actual successful session-handle receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser
open RegistrationNativePlatformPublicAdapterTargetCoordinates (returns parses ordinalFrom parsedOrdinal)
open PqxdhDeploymentInterface (Entry)

/-- The exact count read by the public parsed-ordinal scanner, including rejected decodable attempts. -/
def parsedCount (wire : RegistrationNativeWire.Wire) (transcript : List Entry) : Nat := transcript.countP (parses wire)

/-- The first successful handle reply fixes the ordinal through every later extension. -/
theorem ordinal_keep (wire : RegistrationNativeWire.Wire) (session : Nat) (earlier suffix : List Entry)
    (start ordinal : Nat) (found : ordinalFrom wire session start earlier = some ordinal) :
    ordinalFrom wire session start (earlier ++ suffix) = some ordinal := by
  induction earlier generalizing start with
  | nil => simp [ordinalFrom] at found
  | cons first rest ih =>
    by_cases hit : returns session first = true
    · simpa [ordinalFrom, hit] using found
    · simpa [ordinalFrom, hit] using ih (start + if parses wire first then 1 else 0)
        (by simpa [ordinalFrom, hit] using found)

/-- A newly allocated handle is numbered by exactly the preceding parser prefix. -/
theorem ordinal_fresh (wire : RegistrationNativeWire.Wire) (session start : Nat) (earlier : List Entry)
    (raw : Pqxdh.Bytes) (fresh : ∀ entry ∈ earlier, returns session entry = false) :
    ordinalFrom wire session start (earlier ++ [⟨.inl (.inr (.accept raw)), some session⟩]) =
      some (start + parsedCount wire earlier) := by
  induction earlier generalizing start with
  | nil => simp [ordinalFrom, returns, parsedCount]
  | cons first rest ih =>
    have miss := fresh first List.mem_cons_self
    have later : ∀ entry ∈ rest, returns session entry = false := fun entry present => fresh entry (List.mem_cons_of_mem first present)
    simpa [ordinalFrom, miss, parsedCount, List.countP_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (start + if parses wire first then 1 else 0) later

private theorem raw_miss (session : Nat) (earlier : List Entry)
    (fresh : ∀ entry ∈ earlier, returns session entry = false) :
    PqxdhDeploymentTranscript.acceptOf earlier session = none := by
  rw [PqxdhDeploymentTranscript.acceptOf, List.findSome?_eq_none_iff]
  intro entry present
  have absent := fresh entry present
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> try rfl
    cases reply <;> simp_all [returns]
  · rfl

/-- The fresh handle fixes both its literal public Accept bytes and parser ordinal through every later transcript extension. -/
theorem fresh_receipt (wire : RegistrationNativeWire.Wire) (session : Nat) (earlier later : List Entry)
    (raw : Pqxdh.Bytes) (fresh : ∀ entry ∈ earlier, returns session entry = false) :
    PqxdhDeploymentTranscript.acceptOf ((earlier ++ [⟨.inl (.inr (.accept raw)), some session⟩]) ++ later) session = some raw ∧
      parsedOrdinal wire ((earlier ++ [⟨.inl (.inr (.accept raw)), some session⟩]) ++ later) session = some (parsedCount wire earlier) := by
  constructor
  · have miss := raw_miss session earlier fresh
    unfold PqxdhDeploymentTranscript.acceptOf at miss
    simp [PqxdhDeploymentTranscript.acceptOf, List.findSome?_append, miss]
  · exact ordinal_keep wire session (earlier ++ [⟨.inl (.inr (.accept raw)), some session⟩]) later 0
      (parsedCount wire earlier) (by simpa using ordinal_fresh wire session 0 earlier raw fresh)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.parsedCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.parsedCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.fresh_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.fresh_receipt
