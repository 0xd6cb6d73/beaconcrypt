-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopEvent
/-! The two zero-probability obligations are conclusions of the actual arbitrary public-source run. Ordered stop coupling keeps the target-key event intact and uses the larger protected set on both sides. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle World impl prot eventK eventK_event)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack track stop_exact)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
local notation "coinsP" => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (lastOf : List (Option Handle) → Option Handle) (clientCrypto : Pqxdh.Crypto) (serverKid : U64)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
variable (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK)
variable (before : StateH n source P KemSK)

/-- Exactly the original stacked public work with arbitrary complete incoming client and Word states. -/
noncomputable def sourceWork : OracleComp CellSpec (HPoint n source P KemSK Value) :=
  (simulateQ (stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf clientCrypto serverKid bounds refused)
    (wordH cfg rootIndex target)) work).run (client, before)

variable (crypto : FixedHkdfSha512NoSaltSource) (world : World) (lower upper : Direction → Nat)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (index : Fin (budget.accept + budget.finish)) (winning : Bool)
variable (selector : HPoint n source P KemSK Value → Bool)

/-- On the lower run, a marked completed read supplies an exact candidate or sticky flag, so the keyed event has zero mass. -/
theorem zero₀
    (hspan : ∀ point, (okAt crypto.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt crypto.crypto budget target index direction point) :
    Pr{let result ← (simulateQ (track (prot upper) (impl crypto world lower + coinsP))
      (sourceWork cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before)).run false}[
      eventK crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
        (spanAt crypto.crypto budget target index) (candsAt budget target index) (tposAt crypto.crypto budget target index) result.1 = true ∧ result.2 = true] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported ⟨accepted, marked⟩
  have prior := lower_work_inv cfg rootIndex target crypto world lower upper lastOf clientCrypto serverKid bounds refused
    work client before result supported
  rw [marked] at prior
  have rejected := lower_event_false crypto budget filter guess target index winning world upper selector hspan result.1 prior
  have original := eventK_event crypto world _ _ _ _ result.1 accepted
  rw [rejected] at original
  cases original

/-- On the upper run, a marked completed read forces the actual sticky flag, hence the keyed event has zero mass. -/
theorem zeroS :
    Pr{let result ← (simulateQ (track (prot upper) (impl crypto world upper + coinsP))
      (sourceWork cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before)).run false}[
      eventK crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
        (spanAt crypto.crypto budget target index) (candsAt budget target index) (tposAt crypto.crypto budget target index) result.1 = true ∧ result.2 = true] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported ⟨accepted, marked⟩
  have prior := upper_work_inv cfg rootIndex target crypto world upper lastOf clientCrypto serverKid bounds refused
    work client before result supported
  rw [marked] at prior
  have rejected := upper_event_false crypto budget filter guess target index winning world selector result.1 prior
  have original := eventK_event crypto world _ _ _ _ result.1 accepted
  rw [rejected] at original
  cases original

/-- The same actual source work has equal keyed-event probabilities under pointwise ordered stops in every fixed world. -/
theorem source_stop_raise (ordered : ∀ direction, lower direction ≤ upper direction)
    (hspan : ∀ point, (okAt crypto.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt crypto.crypto budget target index direction point) :
    Pr{let point ← (simulateQ (impl crypto world lower + coinsP)
      (sourceWork cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before))}[
      eventK crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
        (spanAt crypto.crypto budget target index) (candsAt budget target index) (tposAt crypto.crypto budget target index) point = true] =
    Pr{let point ← (simulateQ (impl crypto world upper + coinsP)
      (sourceWork cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before))}[
      eventK crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
        (spanAt crypto.crypto budget target index) (candsAt budget target index) (tposAt crypto.crypto budget target index) point = true] := by
  exact stop_exact (prot upper) (impl crypto world lower + coinsP) (impl crypto world upper + coinsP)
    (ordered_agree crypto world lower upper ordered) _ _
    (zero₀ cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before crypto world lower upper filter guess index winning selector hspan)
    (zeroS cfg rootIndex target lastOf clientCrypto serverKid bounds refused work client before crypto world upper filter guess index winning selector)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sourceWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sourceWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.zero₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.zero₀

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.zeroS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.zeroS

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.source_stop_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.source_stop_raise
