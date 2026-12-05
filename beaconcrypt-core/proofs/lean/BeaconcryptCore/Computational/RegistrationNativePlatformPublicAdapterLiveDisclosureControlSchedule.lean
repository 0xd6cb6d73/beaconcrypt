-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac
/-! A literal finite parent-cell schedule instantiates the control HMAC without an infinite precomputed table. Lookup is first-match on complete parent bytes, so duplicates retain their actual alias rather than creating independent cells. Membership and lookup facts alone establish no freshness or secrecy. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac

abbrev Entries := List (RootOutput × Cell)

noncomputable def lookup (entries : Entries) (parent : RootOutput) : Option Cell := by
  classical
  exact (entries.find? (fun entry => decide (entry.1 = parent))).map Prod.snd

/-- An empty literal schedule has no parent cells. -/
theorem empty (parent : RootOutput) : lookup [] parent = none := by
  simp [lookup]

/-- The first occurrence of the exact parent bytes fixes its single shared cell. -/
theorem head (parent : RootOutput) (cell : Cell) (rest : Entries) :
    lookup ((parent, cell) :: rest) parent = some cell := by
  simp [lookup]

/-- A distinct parent does not consume or rewrite the preceding cell. -/
theorem tail (parent other : RootOutput) (cell : Cell) (rest : Entries) (different : other ≠ parent) :
    lookup ((other, cell) :: rest) parent = lookup rest parent := by
  simp [lookup, different]

/-- Every successful scheduled answer comes from an actual finite list member at the same complete parent address. -/
theorem member (entries : Entries) (parent : RootOutput) (cell : Cell) (found : lookup entries parent = some cell) :
    (parent, cell) ∈ entries := by
  classical
  unfold lookup at found
  cases result : entries.find? (fun entry => decide (entry.1 = parent)) with
  | none => simp only [result, Option.map_none] at found; cases found
  | some entry =>
    have inside := List.mem_of_find?_eq_some result
    have same := List.find?_some result
    have address : entry.1 = parent := of_decide_eq_true same
    simp only [result, Option.map_some, Option.some.injEq] at found
    rcases entry with ⟨key, value⟩
    simp only at address found
    subst key
    subst value
    exact inside

noncomputable def setup (entries : Entries) (rootInput : Pqxdh.Bytes) (root : RootOutput) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup (hmac (lookup entries) rootInput root)

/-- The actual root source uses this same finitely described HMAC schedule. -/
theorem root (entries : Entries) (rootInput : Pqxdh.Bytes) (word : RootOutput) :
    Pqxdh.rootSecret (setup entries rootInput word).source.crypto rootInput = word.toList :=
  source_root (lookup entries) rootInput word

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.head
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.tail
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.member' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.member
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule.root
