-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFinishSource

/-! Source Finish owner-index preservation survives the proof-directed World-only restriction and installation-slot routing. The actual external prefix and post callbacks therefore preserve owner indices and issue no World-owner append request. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativeBeaconFrontend (Trusted Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (OnlyWorld Quiet restrict)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env runFrontend route prepareTail postTail)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P α ι : Type} {base : OracleSpec ι}
private def finishTailKey (before : Tail n mlSource KemSK P) : List Nat := before.beacons.map (·.worldOwner)

private theorem finish_restrict_query (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (next : (PqxdhRecordLiftInterface.EnvEffects n).Range query → OracleComp (Trusted n KemSK) α)
    (quiet : (liftM ((Trusted n KemSK).query (.inl query)) >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (liftM ((Trusted n KemSK).query (.inl query)) >>= next) quiet =
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query query) >>= fun reply => restrict (next reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).2 reply) := rfl

/-- Every restricted World-only outcome is an outcome of the original full source program. -/
theorem finish_restrict_support (work : OracleComp (Trusted n KemSK) α) (quiet : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    support (restrict work quiet) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact Set.Subset.refl _
  | query_bind query next ih =>
    intro result reached
    rcases query with effect | privateQuery
    · rw [finish_restrict_query, mem_support_bind_iff] at reached
      obtain ⟨reply, _called, continued⟩ := reached
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query _ _, ih reply _ continued⟩
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1)

/-- Restricting the source frontend preserves its zero-append footprint. -/
theorem finish_restrict_frozen (work : OracleComp (Trusted n KemSK) α) (quiet : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (frozen : work.AllQueriesSatisfy (SourceFrozen (KemSK := KemSK))) : (restrict work quiet).AllQueriesSatisfy Frozen := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rcases query with effect | privateQuery
    · obtain ⟨first, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp frozen
      rw [finish_restrict_query]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr first) (fun reply => ih reply _ (later reply))
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1)

/-- Rerouting an installation kernel never changes whether the source effect appends an owner. -/
theorem finish_route_frozen (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (frozen : Frozen query) :
    (route slot query).AllQueriesSatisfy Frozen := by
  rcases query with coin | capability
  · exact (allQueriesSatisfy_query_iff _ _).mpr frozen
  · cases capability <;> exact (allQueriesSatisfy_query_iff _ _).mpr frozen

/-- The actual World-external frontend retains source owner indices and the no-append footprint. -/
theorem finish_frontend_indices (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource α)
    (quiet : Quiet work) (kept : FrontKeeps work) : Keeps finishTailKey (runFrontend (P := P) slot work quiet) := by
  intro before
  constructor
  · intro result reached
    change result ∈ support (_ <$> _) at reached
    rw [support_map] at reached
    obtain ⟨actual, called, rfl⟩ := reached
    have sourceCalled := finish_restrict_support _ (quiet _ _) (simulate_support (route slot) _ called)
    exact (kept before.beacons (RegistrationWorldAgreementCompiler.erase before.world)).1 actual sourceCalled
  · change (_ <$> simulateQ (route slot) (restrict
      ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world)) (quiet _ _))).AllQueriesSatisfy Frozen
    apply RegistrationNativeHiddenAllocationCore.mapped
    exact RegistrationNativeHiddenAllocationCore.simulation (route slot) Frozen Frozen
      (finish_route_frozen slot) _ (finish_restrict_frozen _ (quiet _ _)
        (kept before.beacons (RegistrationWorldAgreementCompiler.erase before.world)).2)

/-- The pre-verification rejection write-back (c5ed42a8) only changes the selected owner's phase, so it retains source owner indices. -/
private theorem front_restored (index : Nat) (owner : Owner mlSource) (reply : α) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply :
      RegistrationNativeBeaconFrontend.M n KemSK mlSource RegistrationServerRoleBackend.State α) :=
  front_bind _ _ (front_phase index _) (fun _ => front_pure _)

/-- Every failure, pre-verification rejection or authenticated result of the actual prefix choice preserves owner indices. -/
theorem finish_choice_indices (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Keeps finishTailKey (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail
      (n := n) (KemSK := KemSK) (P := P) index owner oneTime reply) := by
  cases reply with
  | fail error | div => exact keeps_map _ _ _ (finish_frontend_indices none _ _ (front_rejected owner _))
  | ok result =>
    cases result with
    | Err error =>
      cases error with
      | Rejected _ => exact keeps_map _ _ _ (finish_frontend_indices none _ _ (front_restored index owner _))
      | Aborted _ => exact keeps_map _ _ _ (finish_frontend_indices none _ _ (front_rejected owner _))
    | Ok authenticated => exact keeps_pure _ _

/-- The real moved-InitSent prefix and mandatory authentication preserve owner indices. -/
theorem finish_active_indices (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Keeps finishTailKey (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
      (n := n) (mlSource := mlSource) (P := P) setup index owner oneTime pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
  exact keeps_bind _ _ _ (finish_frontend_indices none _ _ (front_prepare setup index pending aborted packet))
    (finish_choice_indices index owner oneTime)

private theorem finish_get_indices : Keeps finishTailKey (get : StateT (Tail n mlSource KemSK P) (Env n) _) := by
  intro before
  refine ⟨?_, allQueriesSatisfy_pure _ _⟩
  intro result reached
  simp only [StateT.run_get, mem_support_pure_iff] at reached
  cases reached
  rfl

/-- Absent, inactive, failed and active source prefix branches all preserve owner indices. -/
theorem finish_prepare_indices (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) :
    Keeps finishTailKey (prepareTail (n := n) (mlSource := mlSource) (P := P) setup index packet) := by
  unfold prepareTail
  apply keeps_bind _ _ _ finish_get_indices
  intro before
  cases found : before.beacons[index]? with
  | none =>
    dsimp only
    exact keeps_pure _ _
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | aborted control | established completed =>
      dsimp only
      exact keeps_pure _ _
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div =>
        dsimp only
        exact keeps_pure _ _
      | ok value =>
        dsimp only
        exact finish_active_indices setup index owner oneTime pending value packet

/-- The actual first-record/open/install post, for any installation route, preserves owner indices. -/
theorem finish_post_indices (slot : Option (PqxdhRecordLiftInterface.Slot n)) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) :
    Keeps finishTailKey (postTail (n := n) (P := P) slot setup wire index owner ready output) :=
  finish_frontend_indices slot _ _ (front_entryAfter setup wire index owner ready output)


/-- Every concrete Beacon primitive leaf preserves owner indices; its only World requests are coins. -/
theorem finish_kernel_indices (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    Keeps finishTailKey (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) := by
  rcases query with (other | (provider | key)) | root
  · exact keeps_lift _ _ (coins_frozen _)
  · apply keeps_local
    intro before result reached
    change result ∈ support (_ <$> _) at reached
    rw [support_map] at reached
    obtain ⟨inner, _called, rfl⟩ := reached
    rfl
  · cases exposed
    · exact keeps_lift _ _ (coins_frozen _)
    · apply keeps_local
      intro before result reached
      change result ∈ support (_ <$> _) at reached
      rw [support_map] at reached
      obtain ⟨inner, _called, rfl⟩ := reached
      rfl
  · exact keeps_pure _ _

/-- Recording the concrete Beacon agreement requests and running its actual primitive leaves preserves owner indices. -/
theorem finish_agreement_indices (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    Keeps finishTailKey (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) := by
  intro before
  exact keeps_simulate finishTailKey _
    (finish_kernel_indices setup selected pairs publicKey challenge exposed owner oneTime) _
    {before with world := {before.world with requests := before.world.requests ++ RegistrationWorldAgreement.recorded query.1}}

/-- The tail lens transports a kept callback even when its program depends on the original complete entry state. -/
theorem finish_tail_indices
    (work : State n mlSource KemSK P → StateT (Tail n mlSource KemSK P) (Env n) α)
    (kept : ∀ before, Keeps finishTailKey (work before)) :
    Keeps ownerIndices (fun before => (fun result => (result.1, leave tailLens before result.2)) <$>
      (work before).run (tail before)) := by
  intro before
  constructor
  · intro result reached
    change result ∈ support (_ <$> _) at reached
    rw [support_map] at reached
    obtain ⟨inner, called, rfl⟩ := reached
    exact (kept before (tail before)).1 inner called
  · exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (kept before (tail before)).2

/-- Every actual Finish callback leaf preserves owner indices when its supplied agreement interpreter does. -/
theorem finish_handler_indices (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (kept : ∀ owner oneTime query, Keeps finishTailKey (old owner oneTime query))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
      hide hmac old setup wire index packet query) := by
  rcases query with ⟨⟩ | ⟨owner, oneTime, driver | ready⟩
  · exact finish_tail_indices _ (fun _ => finish_prepare_indices setup index packet)
  · rcases driver with received | agreement
    · exact receive_indices setup.source hmac received
    · exact liftOld_indices (old owner oneTime) agreement (kept owner oneTime agreement)
  · exact finish_tail_indices _ (fun _ => finish_post_indices _ setup wire index owner ready _)

/-- The complete actual World-external Finish callback preserves immutable owner indices and emits no owner allocation, including every failure branch and either exposure mode. -/
theorem finish_indices (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish
      (n := n) (P := P) hide setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
      setup wire index packet) := by
  exact keeps_simulate ownerIndices _
    (finish_handler_indices hide setup.hmac _
      (finish_agreement_indices setup selected pairs publicKey challenge exposed) setup wire index packet) _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_route_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_route_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_frontend_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_frontend_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_choice_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_choice_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_active_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_active_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_prepare_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_prepare_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_post_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_post_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_kernel_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_kernel_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_agreement_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_agreement_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_tail_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_tail_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_handler_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_handler_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_indices
