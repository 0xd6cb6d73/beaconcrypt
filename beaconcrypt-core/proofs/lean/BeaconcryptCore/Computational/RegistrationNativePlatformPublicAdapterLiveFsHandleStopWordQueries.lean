-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopClientQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopStack
/-! The actual tracked Word interpreter discharges all local query facts of the client induction. Non-read callbacks retain only the external marker; actual reads return the precise protected value/stop relation with every reached Word field retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery ReadReply)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle World impl prot)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply track)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
local notation "coinsP" => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (crypto : FixedHkdfSha512NoSaltSource) (world : World) (lower upper : Direction → Nat)

/-- The exact original Word service over the tracked fixed-world cell service and source coins. -/
noncomputable def trackedWord : QueryImpl (VSpec Handle (List (Option Handle)) source KemSK)
    (StateT (StateH n source P KemSK × Bool) ProbComp) :=
  stack (wordH cfg rootIndex target) (track (prot upper) (impl crypto world lower + coinsP))

/-- Actual non-read Word callbacks retain the tracker while returning their full reached Word state. -/
theorem tracked_word_free (query : VQuery) (allowed : NonRead query) (before : StateH n source P KemSK × Bool)
    (result : (VSpec Handle (List (Option Handle)) source KemSK).Range query × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((trackedWord cfg rootIndex target crypto world lower upper query).run before)) :
    result.2.2 = before.2 := by
  unfold trackedWord at supported
  rw [stack_apply, support_map] at supported
  obtain ⟨raw, actual, rfl⟩ := supported
  rw [track_quiet upper (impl crypto world lower + coinsP) _ (word_quiet cfg rootIndex target query allowed before.1) before.2] at actual
  obtain ⟨native, _actual, rfl⟩ := mem_support_map_peel _ _ actual
  rfl

/-- The actual lower-stop read returns its exact protected-value-or-stop fact, without an invariant premise. -/
theorem tracked_word_read_lower (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateH n source P KemSK × Bool)
    (result : ReadReply source KemSK × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((trackedWord cfg rootIndex target crypto world lower upper (.read transcript request)).run before)) :
    ReadSafe (ProtectedValue crypto world upper) before.2 result.2.2 result.1 := by
  unfold trackedWord at supported
  rw [stack_apply, support_map] at supported
  obtain ⟨raw, actual, rfl⟩ := supported
  exact read_lower_safe crypto world lower upper cfg.created cfg.credential target transcript request before.1 before.2 raw actual

/-- The actual upper-stop read has only an earlier mark or its source stop/policy branch. -/
theorem tracked_word_read_upper (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateH n source P KemSK × Bool)
    (result : ReadReply source KemSK × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((trackedWord cfg rootIndex target crypto world upper upper (.read transcript request)).run before)) :
    ReadSafe (fun _ => False) before.2 result.2.2 result.1 := by
  unfold trackedWord at supported
  rw [stack_apply, support_map] at supported
  obtain ⟨raw, actual, rfl⟩ := supported
  exact read_upper_safe crypto world upper cfg.created cfg.credential target transcript request before.1 before.2 raw actual

/-- The actual lower source run derives its completed client invariant from an initially clear tracker. -/
theorem lower_program_inv {Value : Type} (lastOf : List (Option Handle) → Option Handle)
    (clientCrypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK)
    (before : StateH n source P KemSK)
    (result : Value × (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK × (StateH n source P KemSK × Bool)))
    (supported : result ∈ support ((simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf clientCrypto serverKid bounds refused)
      (trackedWord cfg rootIndex target crypto world lower upper)) work).run (client, (before, false)))) :
    ClientInv (ProtectedValue crypto world upper) result.2.1 result.2.2.2 :=
  client_program_inv (trackedWord cfg rootIndex target crypto world lower upper)
    (tracked_word_free cfg rootIndex target crypto world lower upper) (ProtectedValue crypto world upper)
    (tracked_word_read_lower cfg rootIndex target crypto world lower upper)
    lastOf clientCrypto serverKid bounds refused work client (before, false) (by simp [ClientInv]) result supported

/-- The actual upper source run derives sticky-flag protection with no initial/source invariant premise. -/
theorem upper_program_inv {Value : Type} (lastOf : List (Option Handle) → Option Handle)
    (clientCrypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK)
    (before : StateH n source P KemSK)
    (result : Value × (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK × (StateH n source P KemSK × Bool)))
    (supported : result ∈ support ((simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf clientCrypto serverKid bounds refused)
      (trackedWord cfg rootIndex target crypto world upper upper)) work).run (client, (before, false)))) :
    ClientInv (fun _ => False) result.2.1 result.2.2.2 :=
  client_program_inv (trackedWord cfg rootIndex target crypto world upper upper)
    (tracked_word_free cfg rootIndex target crypto world upper upper) (fun _ => False)
    (tracked_word_read_upper cfg rootIndex target crypto world upper)
    lastOf clientCrypto serverKid bounds refused work client (before, false) (by simp [ClientInv]) result supported

/-- Raw tracking of the exact original lower stacked work retains the same full client/Word output. -/
theorem lower_work_inv {Value : Type} (lastOf : List (Option Handle) → Option Handle)
    (clientCrypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK)
    (before : StateH n source P KemSK)
    (result : (Value × (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK × StateH n source P KemSK)) × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world lower + coinsP))
      ((simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf clientCrypto serverKid bounds refused)
        (wordH cfg rootIndex target)) work).run (client, before))).run false)) :
    ClientInv (ProtectedValue crypto world upper) result.1.2.1 result.2 := by
  rw [tracked_program_associate] at supported
  obtain ⟨grouped, actual, rfl⟩ := mem_support_map_peel _ _ supported
  exact lower_program_inv cfg rootIndex target crypto world lower upper lastOf clientCrypto serverKid bounds refused
    work client before grouped actual

/-- Raw tracking of the actual larger stop derives the final sticky flag on every marked outcome. -/
theorem upper_work_inv {Value : Type} (lastOf : List (Option Handle) → Option Handle)
    (clientCrypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK)
    (before : StateH n source P KemSK)
    (result : (Value × (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK × StateH n source P KemSK)) × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world upper + coinsP))
      ((simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf clientCrypto serverKid bounds refused)
        (wordH cfg rootIndex target)) work).run (client, before))).run false)) :
    ClientInv (fun _ => False) result.1.2.1 result.2 := by
  rw [tracked_program_associate] at supported
  obtain ⟨grouped, actual, rfl⟩ := mem_support_map_peel _ _ supported
  exact upper_program_inv cfg rootIndex target crypto world upper lastOf clientCrypto serverKid bounds refused
    work client before grouped actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.trackedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.trackedWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_read_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_read_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_read_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_word_read_upper

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_program_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_program_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_work_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_work_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_work_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_work_inv
