-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
/-! Exact raw successful Accept receipts for the existing broad designation prefix. The projection is private proof bookkeeping and does not add a public command, observation or original-packet condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Entry OrdinarySpec SourceSpec project)
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation (Receipt publicReceipt publicReceipts)

def rawAccept : (query : OrdinarySpec.Domain) → SourceSpec.Range query → Option (Pqxdh.Bytes × Nat)
  | .inr (.accept input), some handle => some (TranscriptAuthParts.absSlice input, handle)
  | _, _ => none

def publicRaw : Entry → Option (Pqxdh.Bytes × Nat)
  | ⟨.inl (.inr (.accept input)), some handle⟩ => some (TranscriptAuthParts.absSlice input, handle)
  | _ => none

def raws (entries : List Entry) : List (Pqxdh.Bytes × Nat) := entries.filterMap publicRaw

/-- The actual ordinary projection retains exactly its successful raw Accept bytes and returned handle. -/
theorem ordinary (query : OrdinarySpec.Domain) (reply : SourceSpec.Range query) :
    publicRaw ⟨.inl query, project query reply⟩ = rawAccept query reply := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> first | rfl | (cases reply <;> rfl)

/-- A broad designation Accept entry has exactly the same successful raw receipt. -/
theorem designation (entry : Entry) (raw : Pqxdh.Bytes) (session : Nat)
    (selected : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry entry =
      some ⟨.inl (.inr (.accept raw)), some session⟩) :
    publicRaw entry = some (raw, session) := by
  rcases entry with ⟨query, reply⟩
  cases query with
  | inl query => cases query with
    | inl coin => cases selected
    | inr command => cases command <;> cases selected; rfl
  | inr query => cases query; cases selected

/-- The unchanged acceptOf selector retains its literal bytes and successful-session handle in the source receipt projection. -/
theorem accepted_mem (entries : List Entry) (raw : Pqxdh.Bytes) (session : Nat)
    (selected : PqxdhDeploymentTranscript.acceptOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) session = some raw) :
    (raw, session) ∈ raws entries := by
  have member := PqxdhDeploymentKemTransfer.acceptOf_mem _ session raw selected
  obtain ⟨entry, present, designated⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨entry, present, designation entry raw session designated⟩

/-- A successful decoded receipt comes from the same literal raw bytes, without reconstructing or restricting the source packet. -/
theorem decoded_mem (wire : RegistrationNativeWire.Wire) (entries : List Entry)
    (packet : registration.InitPacket) (session : Nat)
    (member : Receipt.accept packet session ∈ publicReceipts wire entries) :
    ∃ raw, (raw, session) ∈ raws entries ∧ RegistrationNativeWire.readInit wire raw = some packet := by
  obtain ⟨entry, present, same⟩ := List.mem_filterMap.mp member
  rcases entry with ⟨query, reply⟩
  cases query with
  | inl query => cases query with
    | inl coin => cases same
    | inr command => cases command with
      | accept input =>
        cases reply with
        | none => cases same
        | some handle =>
          change (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice input)).map
            (fun decoded => Receipt.accept decoded handle) = some (.accept packet session) at same
          obtain ⟨decoded, parsed, equal⟩ := Option.map_eq_some_iff.mp same
          obtain ⟨rfl, rfl⟩ := Receipt.accept.inj equal
          exact ⟨TranscriptAuthParts.absSlice input, List.mem_filterMap.mpr ⟨_, present, rfl⟩, parsed⟩
      | create _ _ _ | bundle _ => cases reply <;> cases same
      | build _ _ | finish _ _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => cases same
  | inr query => cases query; cases same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.ordinary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.designation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.designation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.accepted_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.accepted_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.decoded_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.decoded_mem
