-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial
/-! The finite control schedule can use distinct source words selected outside an actual finite byte-knowledge set, with a false marker under the abstract word encoding. This makes no concrete-byte parity assumption. The excluded set and initialized source/freshness association remain separate obligations. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule

/-- A finite family supplies one KEM tag, a root and fourteen directional chain/key words without a byte-encoding assumption. -/
theorem choose (excluded : Finset RootOutput) (small : excluded.card + 16 < 2 ^ 255) :
    ∃ words : Fin 16 → RootOutput, Function.Injective words ∧
      ∀ index, PqxdhServerAuthWitnessDh.wordEncoding (words index) 0 = false ∧ words index ∉ excluded := by
  obtain ⟨values, length, nodup, available⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_family excluded 16 small
  let slot : Fin 16 → Fin values.length := fun i => ⟨i.val, by omega⟩
  refine ⟨fun i => values.get (slot i), ?_, ?_⟩
  · intro left right same
    have equal := (List.nodup_iff_injective_get.mp nodup) same
    exact Fin.ext (congrArg (fun i : Fin values.length => i.val) equal)
  · intro i
    exact available _ (List.get_mem values (slot i))

def entries (words : Fin 16 → RootOutput) : Entries := [
  (words 1, ⟨words 2, words 6⟩),
  (words 2, ⟨words 10, words 3⟩),
  (words 3, ⟨words 11, words 4⟩),
  (words 4, ⟨words 12, words 5⟩),
  (words 6, ⟨words 13, words 7⟩),
  (words 7, ⟨words 14, words 8⟩),
  (words 8, ⟨words 15, words 9⟩)]

/-- One literal parent-address table fixes both complete paths; no independent cell is created for an alias. -/
theorem cells (words : Fin 16 → RootOutput) (distinct : Function.Injective words) :
    lookup (entries words) (words 1) = some ⟨words 2, words 6⟩ ∧
    lookup (entries words) (words 2) = some ⟨words 10, words 3⟩ ∧
    lookup (entries words) (words 3) = some ⟨words 11, words 4⟩ ∧
    lookup (entries words) (words 4) = some ⟨words 12, words 5⟩ ∧
    lookup (entries words) (words 6) = some ⟨words 13, words 7⟩ ∧
    lookup (entries words) (words 7) = some ⟨words 14, words 8⟩ ∧
    lookup (entries words) (words 8) = some ⟨words 15, words 9⟩ := by
  classical
  simp [lookup, entries, distinct.eq_iff]

noncomputable def hmac (words : Fin 16 → RootOutput) (input : Pqxdh.Bytes) : HmacSha512 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.hmac (lookup (entries words)) input (words 1)
noncomputable def crypto (words : Fin 16 → RootOutput) (input : Pqxdh.Bytes) : Pqxdh.Crypto :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto (hmac words input)

/-- The actual initializer uses the very same complete source cell to obtain both directional seeds. -/
theorem initial (words : Fin 16 → RootOutput) (distinct : Function.Injective words)
    (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.rootChains (crypto words input) (words 1).toList = ((words 2).toList, (words 6).toList) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial (lookup (entries words)) input shape
    (words 1) (words 1) _ (cells words distinct).1

/-- The Server source consumes registration sequence one and reaches two later, distinct ordinary keys and a still later chain. -/
theorem server_path (words : Fin 16 → RootOutput) (distinct : Function.Injective words)
    (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.nextChain (crypto words input) (words 2).toList = (words 3).toList ∧
    Pqxdh.nextChain (crypto words input) (words 3).toList = (words 4).toList ∧
    Pqxdh.nextChain (crypto words input) (words 4).toList = (words 5).toList ∧
    Pqxdh.msgMaterial (crypto words input) (words 3).toList = ((words 11).toList, List.replicate 12 0) :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.1⟩

/-- The opposite source direction also advances beyond its nonfirst ordinary message to a later retained chain. -/
theorem beacon_path (words : Fin 16 → RootOutput) (distinct : Function.Injective words)
    (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.nextChain (crypto words input) (words 6).toList = (words 7).toList ∧
    Pqxdh.nextChain (crypto words input) (words 7).toList = (words 8).toList ∧
    Pqxdh.nextChain (crypto words input) (words 8).toList = (words 9).toList ∧
    Pqxdh.msgMaterial (crypto words input) (words 7).toList = ((words 14).toList, List.replicate 12 0) :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.2.2.2.2,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material (lookup (entries words)) input shape (words 1) _ _ (cells words distinct).2.2.2.2.2.1⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.choose

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.server_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.server_path

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.beacon_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAbstractPaths.beacon_path
