-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl

/-! A successful original Finish installs the root-aligned kernel from the same observed root reference and first opening. Original copying, refusal, abort and Rust outcomes remain; the controller supplies local reference and route facts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (RootKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState (ReferenceObserved)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

private abbrev Lower := List (Option CellService.Handle) × State n source P KemSK
private abbrev Output := ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) × Lower (n := n) (source := source) (P := P) (KemSK := KemSK)

private def ReplyKernel (index : Nat) (reply : RustM (Option Pqxdh.Bytes)) (after : Lower (n := n) (source := source) (P := P) (KemSK := KemSK)) : Prop :=
  ∀ bytes, reply = ok (some bytes) → ∀ rootHandle, last after.1 = some rootHandle → ∃ current,
    kernel (.beacon index) after.2.1.1 = some current ∧ RootKernel rootHandle .beaconToServer current

private theorem rejected_reply (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : RustM (Option Pqxdh.Bytes))
    (negative : ∀ bytes, reply ≠ ok (some bytes))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : Output (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.rejectedBase owner reply).run owners).run environment).run before))
    (index : Nat) : ReplyKernel index result.1.1.1 result.2 := by
  simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  intro bytes returned
  exact False.elim (negative bytes returned)

private theorem install_root (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : Completed Kernel) (rootHandle : CellService.Handle) (aligned : RootKernel rootHandle .beaconToServer completed.kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (observed : last before.1 = some rootHandle)
    (route : (before.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner)
    (result : Output (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.installContinuation index owner completed).run owners).run environment).run before)) :
    ReplyKernel index result.1.1.1 result.2 := by
  unfold Component.BeaconFinish.installContinuation at reached
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
      simp only [copied, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      intro bytes impossible
      cases impossible
  | div =>
      simp only [copied, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      intro bytes impossible
      cases impossible
  | ok copiedBytes =>
      simp only [copied, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨installed, called, continued⟩ := reached
      simp only [Component.BeaconFinish.beaconInstallBase, StateT.run, support_map] at called
      obtain ⟨actual, installedAt, paired⟩ := called
      subst installed
      cases flag : actual.1 with
      | false =>
          simp only [Component.BeaconFinish.installSuffix, flag, Bool.false_eq_true, ite_false] at continued
          exact rejected_reply owner (.ok none) (by intro bytes impossible; cases impossible)
            owners environment (before.1, actual.2) result continued index
      | true =>
          have located := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_inserted
            owner.worldOwner index ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
            completed.kernel before.2 route actual installedAt flag
          simp only [Component.BeaconFinish.installSuffix, flag, ite_true, StateT.run_map, support_map] at continued
          obtain ⟨phased, phaseCalled, rfl⟩ := continued
          dsimp only [Component.BeaconFinish.phaseBase, StateT.run] at phaseCalled
          simp only [support_pure, Set.mem_singleton_iff] at phaseCalled
          subst phased
          intro bytes _ otherRoot lastRoot
          have same : otherRoot = rootHandle := Option.some.inj (lastRoot.symm.trans observed)
          subst otherRoot
          exact ⟨completed.kernel, located, aligned⟩

private theorem after_opening_root (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted))
    (rootHandle : CellService.Handle)
    (aligned : ∀ completed, opened = ok (.Ok completed) → RootKernel rootHandle .beaconToServer completed.kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (observed : last before.1 = some rootHandle)
    (route : (before.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner)
    (result : Output (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before)) :
    ReplyKernel index result.1.1.1 result.2 := by
  cases opened with
  | fail error => exact rejected_reply owner (.fail error) (by intro bytes impossible; cases impossible) owners environment before result reached index
  | div => exact rejected_reply owner .div (by intro bytes impossible; cases impossible) owners environment before result reached index
  | ok outcome =>
      cases outcome with
      | Err aborted => exact rejected_reply owner (.ok none) (by intro bytes impossible; cases impossible) owners environment before result reached index
      | Ok completed => exact install_root index owner completed rootHandle (aligned completed rfl) owners environment before observed route result reached

/-- The actual post-opening controller derives the new installed root kernel from its same observed ready reference; the full client supplies these local facts internally. -/
theorem post_root (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (observed : ∀ actual, ready = ok (some actual) → ReferenceObserved actual before)
    (route : (before.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner)
    (result : Output (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.post kdf index owner ready).run owners).run environment).run before)) :
    ∀ bytes, result.1.1.1 = ok (some bytes) → ∀ rootHandle, last result.2.1 = some rootHandle → ∃ current,
      kernel (.beacon index) result.2.2.1.1 = some current ∧ RootKernel rootHandle .beaconToServer current := by
  cases ready with
  | fail error => exact rejected_reply owner (.fail error) (by intro bytes impossible; cases impossible) owners environment before result reached index
  | div => exact rejected_reply owner .div (by intro bytes impossible; cases impossible) owners environment before result reached index
  | ok optional =>
      cases optional with
      | none => exact rejected_reply owner (.ok none) (by intro bytes impossible; cases impossible) owners environment before result reached index
      | some actual =>
          obtain ⟨rootHandle, lastRoot, rootValue⟩ := observed actual rfl
          simp only [Component.BeaconFinish.post, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨opened, called, continued⟩ := reached
          have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_fields
            kdf actual owners environment before opened called
          have nowObserved : last opened.2.1 = some rootHandle := by rw [fields.1.2.1]; exact lastRoot
          have nowRoute : (opened.2.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner := by
            rw [fields.1.1.2.2.2.2]
            exact route
          apply after_opening_root index owner opened.1.1.1 rootHandle ?_ opened.1.1.2 opened.1.2 opened.2 nowObserved nowRoute result continued
          intro completed successful
          rw [← rootValue]
          exact fields.2 completed successful

open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon (OwnerIndices)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem client_run {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source))
      (StateT σ m)) (before : σ) :
    (simulateQ impl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before =
      (impl (.inl ())).run before >>= fun first => match first.1 with
        | .finished result => pure (result, first.2)
        | .authenticated owner oneTime authenticated =>
            (simulateQ (fun query => impl (.inr (owner, oneTime, .inl query)))
              (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run first.2 >>=
              fun middle => (impl (.inr (owner, oneTime, .inr
                (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1)))).run middle.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  apply bind_congr
  rintro ⟨prepared, after⟩
  cases prepared with
  | finished result => simp
  | authenticated owner oneTime authenticated =>
    have lifted : (impl ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime) ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift =
          fun query => impl (.inr (owner, oneTime, .inl query)) := by
      funext query
      simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift, simulateQ_spec_query]
      exact _root_.simulateQ_spec_query impl (.inr (owner, oneTime, .inl query))
    dsimp only
    rw [← QueryImpl.simulateQ_compose]
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
    rw [simulateQ_bind, ← QueryImpl.simulateQ_compose, lifted, StateT.run_bind]
    apply bind_congr
    intro middle
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]
    exact congrArg (fun work : StateT σ m (RustM (Option Pqxdh.Bytes)) => work.run middle.2)
      (_root_.simulateQ_spec_query impl (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1))))

private theorem body_root (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (same : OwnerIndices owners = OwnerIndices before.2.1.1.beacons)
    (result : Output (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.body setup selected pairs publicKey challenge exposed
      rootIndex index packet).run owners).run environment).run before)) :
    ReplyKernel index result.1.1.1 result.2 := by
  unfold Component.BeaconFinish.body at reached
  rw [client_run] at reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨prepared, called, continued⟩ := reached
  change prepared ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at called
  cases choice : prepared.1.1.1 with
  | finished reply =>
      rw [choice] at continued
      change result ∈ support (pure (((reply, prepared.1.1.2), prepared.1.2), prepared.2)) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      intro bytes successful
      exact False.elim (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_finished setup index packet
        owners environment before prepared called bytes (choice.trans (congrArg _ successful)))
  | authenticated owner oneTime authenticated =>
      rw [choice] at continued
      change result ∈ support (do
        let middle ← (((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed owner oneTime
          rootIndex authenticated).run prepared.1.1.2).run prepared.1.2).run prepared.2
        (((Component.BeaconFinish.post setup.source index owner
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1.1.1)).run
            middle.1.1.2).run middle.1.2).run middle.2) at continued
      rw [mem_support_bind_iff] at continued
      obtain ⟨middle, agreed, posted⟩ := continued
      change middle ∈ support ((((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed
        owner oneTime rootIndex authenticated).run prepared.1.1.2).run prepared.1.2).run prepared.2) at agreed
      change result ∈ support ((((Component.BeaconFinish.post setup.source index owner
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1.1.1)).run
          middle.1.1.2).run middle.1.2).run middle.2) at posted
      have member := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_owner setup index packet
        owners environment before prepared called owner oneTime authenticated choice
      have prepareFields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_fields setup index packet
        owners environment before prepared called
      have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.agreement_root_fields setup selected pairs publicKey challenge exposed
        owner oneTime rootIndex authenticated prepared.1.1.2 prepared.1.2 prepared.2 middle agreed
      have routeBefore : (before.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner := by
        have route := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.route_at owners before.2.1.1.beacons same index
        rw [member, Option.map_some] at route
        exact route.symm
      have route : (middle.2.2.1.1.beacons[index]?).map (·.worldOwner) = some owner.worldOwner := by
        rw [fields.1.1.1, prepareFields.1.1]
        exact routeBefore
      exact post_root setup.source index owner _ middle.1.1.2 middle.1.2 middle.2 fields.2 route result posted

/-- The actual observed Finish supplies its route and reference-origin facts internally and installs the kernel of the same final observed root. -/
theorem observed_root (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : RustM (Option Pqxdh.Bytes) × Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    ∀ bytes, result.1 = ok (some bytes) → ∀ rootHandle, last result.2.1 = some rootHandle → ∃ current,
      kernel (.beacon index) result.2.2.1.1 = some current ∧ RootKernel rootHandle .beaconToServer current := by
  rw [Component.BeaconFinish.observed_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have root := body_root setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) rfl actual called
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.body_fields setup selected pairs publicKey challenge exposed
    rootIndex index packet (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) actual called
  have indices : OwnerIndices actual.1.1.2 = OwnerIndices actual.2.2.1.1.beacons :=
    fields.2.trans (congrArg OwnerIndices fields.1.1).symm
  intro bytes successful rootHandle lastRoot
  obtain ⟨current, located, aligned⟩ := root bytes successful rootHandle lastRoot
  refine ⟨current, ?_, aligned⟩
  change kernel (.beacon index) {actual.2.2.1.1 with beacons := actual.1.1.2} = some current
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.kernel_indices actual.2.2.1.1 actual.1.1.2 indices]
  exact located

/-- Complete original Finish relates the actual successful reply and final observation to the same installed complementary kernel. -/
theorem finish_root (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    ∀ bytes, result.1.1 = ok (some bytes) → ∀ rootHandle, last result.1.2 = some rootHandle → ∃ current,
      kernel (.beacon index) result.2.1.1 = some current ∧ RootKernel rootHandle .beaconToServer current := by
  simp only [Component.BeaconFinish.finish, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact observed_root setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) actual called

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)

/-- The actual successful Finish reply and original last-observation root write preserve the full client/native selected-root association. -/
theorem finish_client (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (client : StateG CellService.Handle source KemSK) (before : State n source P KemSK)
    (held : Coherent client before.1.1)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    Coherent {client with roots := match result.1.1 with
      | .ok (some _) => Function.update client.roots (.beacon index)
          ((last result.1.2).map fun rootHandle => ⟨.beacon, rootHandle, none⟩)
      | _ => client.roots} result.2.1.1 := by
  have prior := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_old_client setup selected pairs publicKey challenge exposed
    rootIndex index packet client before held result reached
  cases reply : result.1.1 with
  | fail error => exact prior
  | div => exact prior
  | ok optional =>
      cases optional with
      | none => exact prior
      | some bytes =>
          apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update
            client result.2.1.1 prior (.beacon index) ((last result.1.2).map fun rootHandle => ⟨.beacon, rootHandle, none⟩)
          intro value present selectedRoot
          cases observed : last result.1.2 with
          | none => simp only [observed, Option.map_none] at present; cases present
          | some rootHandle =>
              simp only [observed, Option.map_some] at present
              cases Option.some.inj present
              obtain ⟨current, located, aligned⟩ := finish_root setup selected pairs publicKey challenge exposed
                rootIndex index packet before result reached bytes reply rootHandle observed
              exact ⟨current, located, aligned selectedRoot⟩

/-- The actual observed Finish supplies the original generic client root update from its returned Rust outcome and final ordered observations. -/
theorem observed_client (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (client : StateG CellService.Handle source KemSK)
    (before : Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (held : Coherent client before.2.1.1)
    (result : RustM (Option Pqxdh.Bytes) × Lower (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reached : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.finishG index
      (RegistrationNativeRawAdapter.resultOption result.1) (last result.2.1) client.roots)} result.2.2.1.1 := by
  have prior := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.2.1.1 result.2.2.1.1 held
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing setup selected pairs publicKey challenge exposed
      rootIndex index packet before result reached)
  cases reply : result.1 with
  | fail error => exact prior
  | div => exact prior
  | ok optional =>
      cases optional with
      | none => exact prior
      | some bytes =>
          apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update
            client result.2.2.1.1 prior (.beacon index) ((last result.2.1).map fun rootHandle => ⟨.beacon, rootHandle, none⟩)
          intro value present selectedRoot
          cases observed : last result.2.1 with
          | none => simp only [observed, Option.map_none] at present; cases present
          | some rootHandle =>
              simp only [observed, Option.map_some] at present
              cases Option.some.inj present
              obtain ⟨current, located, aligned⟩ := observed_root setup selected pairs publicKey challenge exposed
                rootIndex index packet before result reached bytes reply rootHandle observed
              exact ⟨current, located, aligned selectedRoot⟩

/-- The original public Finish wrapper retains the same generic last-observation root update, without replacing Rust or missing-reply outcomes. -/
theorem finish_update (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (client : StateG CellService.Handle source KemSK) (before : State n source P KemSK)
    (held : Coherent client before.1.1)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    Coherent {client with roots := (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.finishG index
      (RegistrationNativeRawAdapter.resultOption result.1.1) (last result.1.2) client.roots)} result.2.1.1 := by
  simp only [Component.BeaconFinish.finish, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact observed_client setup selected pairs publicKey challenge exposed rootIndex index packet client ([], before) held actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.post_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.post_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_update

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.post_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_owner]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.finish_update includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin.observed_client]
