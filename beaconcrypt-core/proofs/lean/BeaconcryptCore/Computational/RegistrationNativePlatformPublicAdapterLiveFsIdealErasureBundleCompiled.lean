-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBundled

/-! The complete original Bundle internally supplies its retained-query restriction before crossing the same original random or approved stamped compiler. Exact replies, complete reached local Word/platform views and both counters remain in one execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Arbitrary original platform work forwards only its original ambient probabilistic draws. -/
theorem bundle_platform_queries {A : Type} (work : StateT P ProbComp A)
    (before : SlotViewType n source P KemSK) :
    ((erasedPlatformWork (source := source) work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedPlatformWork, StateT.run, finish_queries_map_iff] using
    finish_coin_queries (work.run (viewedPlatform (source := source) before))

/-- Every internally restricted Bundle callback has the original retained-query property. -/
theorem bundle_callback_queries {E : Type}
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (BundleRestrictedSpec E n KemSK).Domain) (before : SlotViewType n source P KemSK) :
    ((erasedBundleRestricted (source := source) writer query).run before).AllQueriesSatisfy RetainedServiceQuery := by
  rcases query with ⟨query, allowed⟩
  cases query with
  | inr request => exact bundle_platform_queries (writer request) before
  | inl query => cases query with
    | inr kem => exact False.elim allowed
    | inl effect => cases effect with
      | inl coin => exact finish_erased_coin_queries coin before
      | inr capability => cases capability with
        | hash bytes => exact finish_erased_hash_queries bytes before
        | advanceOwner owner phase =>
            change ((erasedAdvanceWord (source := source) owner phase).run before).AllQueriesSatisfy RetainedServiceQuery
            rw [erased_advance_data]
            exact allQueriesSatisfy_pure _ _
        | peerPresent _ => exact False.elim allowed
        | ownerPresent _ => exact False.elim allowed
        | appendOwner _ _ _ => exact False.elim allowed
        | installServer _ _ _ => exact False.elim allowed
        | installBeacon _ _ _ => exact False.elim allowed

/-- The complete kept actual owner controller supplies its callback restriction without a caller predicate. -/
theorem bundle_execution_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (owners : List (OwnerViewType n source P)) (before : SlotViewType n source P KemSK) :
    ((erasedBundleExecution setup writer index owners).run before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedBundleExecution
  apply finish_queries_state
  exact bundle_callback_queries writer

/-- Actual getter/commit masks and reached-owner rejoin add no query, so the complete kept Bundle is retained internally. -/
theorem erased_bundled_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (before : SlotViewType n source P KemSK) :
    ((erasedBundled (source := source) setup writer index).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedBundled, StateT.run, finish_queries_map_iff] using
    bundle_execution_queries setup writer index before.1.1.2.1 (maskViewedSlot (source := source) before)

/-- The complete ORIGINAL Bundle supplies its own retained-query condition through its exact same free computation. -/
theorem actual_bundled_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    ((BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  have actual := erased_bundled_queries (source := source) setup writer index (slotView direction position before)
  rw [← bundled_view setup checks representation created selected pairs publicKey challenge writer index direction position before] at actual
  exact (finish_queries_map_iff _ _ _).mp actual

/-- Complete actual Bundle crosses the original random compiler with the SAME original reply and full reached local state. -/
theorem bundled_compiled {Kept E I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (before : State n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((erasedBundled (source := source) setup writer index).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto setup.source world stop _ _ _
    (bundled_view setup checks representation created selected pairs publicKey challenge writer index direction position before)
    (actual_bundled_queries setup checks representation created selected pairs publicKey challenge writer index direction position before) (next, replay)

/-- The same actual Bundle compiler keeps the approved original stamp and both reached allocation/replay counters. -/
theorem bundled_compiled_stamped {Kept C E I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (before : State n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((erasedBundled (source := source) setup writer index).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto setup.source world stop _ _ _
    (bundled_view setup checks representation created selected pairs publicKey challenge writer index direction position before)
    (actual_bundled_queries setup checks representation created selected pairs publicKey challenge writer index direction position before) (next, replay)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_execution_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_execution_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundled_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundled_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundled_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundled_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundled_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundled_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundled_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundled_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view]
