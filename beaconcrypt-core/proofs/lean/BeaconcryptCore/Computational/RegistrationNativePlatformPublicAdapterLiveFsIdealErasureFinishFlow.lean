-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePostRun

/-! The literal original Finish body separates its actual preparation, saved-owner agreement driver and post callback without introducing a query or sample. SAME-result forward support supplies the saved physical address internally and preserves it through the actual driver, retaining the changing environment journal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
/-- A full actual interpreted result projects forward to that SAME original free computation's support. -/
theorem finish_interpreted_support {A S : Type} (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (work : OracleComp ServiceSpec A) (before : S) (result : A × S)
    (supported : result ∈ support ((simulateQ handler work).run before)) : result.1 ∈ support work := by
  apply support_simulateQ_run'_subset handler work before
  change result.1 ∈ support (Prod.fst <$> _)
  rw [support_map]
  exact Set.mem_image_of_mem Prod.fst supported

/-- Actual interpreted preparation supplies the saved address on its SAME authenticated result, with no entering address premise. -/
theorem finish_prepare_handler_address {I S : Type} {base : OracleSpec I}
    (handler : QueryImpl ServiceSpec (StateT S ProbComp)) (replay : S)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((simulateQ handler
      ((((prepare setup index packet).run owners).run environment).run before)).run replay))
    (selected : result.1.1.1.1 = .authenticated saved scalar authenticated) :
    ∃ current, result.1.1.1.2[index]? = some current ∧ current.worldOwner = saved.worldOwner :=
  finish_prepare_address setup index packet owners environment before result.1 saved scalar authenticated
    (finish_interpreted_support handler _ replay result supported) selected

/-- The actual interpreted driver preserves its SAME detached owner list without suppressing its request journal or reached state. -/
theorem finish_driver_handler_owners {I A S : Type} {base : OracleSpec I}
    (handler : QueryImpl ServiceSpec (StateT S ProbComp)) (replay : S)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (supported : result ∈ support ((simulateQ handler ((((simulateQ
      (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex) work).run owners).run environment).run before)).run replay)) :
    result.1.1.1.2 = owners :=
  driver_program_owners setup selected pairs publicKey challenge exposed saved oneTime rootIndex work owners environment before result.1
    (finish_interpreted_support handler _ replay result supported)

/-- One actual prepare result followed by its actual driver supplies the post continuation's current/saved address internally. -/
theorem finish_flow_address {I A S : Type} {base : OracleSpec I}
    (handler : QueryImpl ServiceSpec (StateT S ProbComp)) (replay : S)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool) (rootIndex index : Nat)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (prepared : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (preparedSupport : prepared ∈ support ((simulateQ handler
      ((((prepare setup index packet).run owners).run environment).run before)).run replay))
    (preparedReply : prepared.1.1.1.1 = .authenticated saved oneTime authenticated)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (agreement : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (agreementSupport : agreement ∈ support ((simulateQ handler ((((simulateQ
      (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex) work).run
        prepared.1.1.1.2).run prepared.1.1.2).run prepared.1.2)).run prepared.2)) :
    ∃ current, agreement.1.1.1.2[index]? = some current ∧ current.worldOwner = saved.worldOwner := by
  obtain ⟨current, found, address⟩ := finish_prepare_handler_address handler replay setup index packet owners environment before
    prepared saved oneTime authenticated preparedSupport preparedReply
  have same := finish_driver_handler_owners handler prepared.2 setup selected pairs publicKey challenge exposed saved oneTime rootIndex
    work prepared.1.1.1.2 prepared.1.1.2 prepared.1.2 agreement agreementSupport
  exact ⟨current, by rw [same]; exact found, address⟩

/-- The original authenticated agreement client is literally the actual driver followed by its one actual post query. -/
theorem finish_agreement_actual {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool) (rootIndex index : Nat)
    (packet : Option registration.ResponsePacket) (saved : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    simulateQ (finishHandler (n := n) (source := source) (P := P) setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift saved oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)) =
      (do let result ← simulateQ (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
          post setup.source index saved (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result)) := by
  let handler := finishHandler (n := n) (source := source) (P := P) setup selected pairs publicKey challenge exposed rootIndex index packet
  have driver : ((handler ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift saved oneTime) ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift) =
      beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex := by
    funext query
    simp only [handler, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift, simulateQ_spec_query]
    exact simulateQ_spec_query (impl := handler) (.inr (saved, oneTime, .inl query))
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client, simulateQ_bind]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, driver]
  congr 1
  funext result
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]
  exact simulateQ_spec_query (impl := handler) (.inr (saved, oneTime,
    .inr (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result)))

/-- The complete original Finish body is exactly actual preparation followed by the same saved-owner driver and post callback, with all refusal branches retained. -/
theorem finish_body_actual {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool) (rootIndex index : Nat)
    (packet : Option registration.ResponsePacket) :
    body (n := n) (source := source) (P := P) setup selected pairs publicKey challenge exposed rootIndex index packet =
      (do let prepared ← prepare setup index packet
          match prepared with
          | .finished reply => pure reply
          | .authenticated saved oneTime authenticated => do
              let result ← simulateQ (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex)
                (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
              post setup.source index saved (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result)) := by
  simp only [body, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, simulateQ_bind]
  rw [simulateQ_spec_query]
  change ((prepare setup index packet) >>= _) = _
  congr 1
  funext prepared
  cases prepared with
  | finished reply => exact simulateQ_pure _ _
  | authenticated saved oneTime authenticated =>
    exact finish_agreement_actual setup selected pairs publicKey challenge exposed rootIndex index packet saved oneTime authenticated

/-- Actual authenticated choice retains the SAME saved incoming owner, even though its current phase has changed. -/
theorem finish_active_saved {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before))
    (selected : result.1.1.1 = .authenticated saved scalar authenticated) : saved = owner := by
  rw [prepareActive, beacon_bind_run] at supported
  obtain ⟨head, _, tailSupported⟩ := OracleComp.mem_support_bind_peel _ _ supported
  exact (finish_choice_authenticated owner oneTime head.1.1.1 head.1.1.2 head.1.2 head.2 result saved scalar authenticated tailSupported selected).2

/-- The actual whole preparation's saved owner is exactly the original owner found at its input index. -/
theorem finish_prepare_saved {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((((prepare setup index packet).run owners).run environment).run before))
    (selected : result.1.1.1 = .authenticated saved scalar authenticated) : owners[index]? = some saved := by
  have impossible (reply : RustM (Option Pqxdh.Bytes))
      (held : result ∈ support (pure (((Prepared.finished reply, owners), environment), before) : OracleComp ServiceSpec _)) : False := by
    have same : result = (((Prepared.finished reply, owners), environment), before) := by simpa using held
    cases same
    cases selected
  rw [finish_prepare_run] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact False.elim (impossible _ supported)
  | some owner =>
    cases phase : owner.phase with
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact False.elim (impossible _ supported)
      | div =>
        simp only [found, phase, aborted] at supported
        exact False.elim (impossible _ supported)
      | ok control =>
        simp only [found, phase, aborted] at supported
        rw [finish_active_saved setup index owner oneTime pending control packet owners environment before
          result saved scalar authenticated supported selected]
    | fresh =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | freshWithCoins oneTime =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | established completed =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)
    | aborted control =>
      simp only [found, phase] at supported
      exact False.elim (impossible _ supported)

/-- The actual interpreted authenticated preparation retains the original input-index owner, not a separately chosen owner. -/
theorem finish_prepare_handler_saved {I S : Type} {base : OracleSpec I}
    (handler : QueryImpl ServiceSpec (StateT S ProbComp)) (replay : S)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (supported : result ∈ support ((simulateQ handler
      ((((prepare setup index packet).run owners).run environment).run before)).run replay))
    (selected : result.1.1.1.1 = .authenticated saved scalar authenticated) : owners[index]? = some saved :=
  finish_prepare_saved setup index packet owners environment before result.1 saved scalar authenticated
    (finish_interpreted_support handler _ replay result supported) selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_interpreted_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_interpreted_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_address
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_handler_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_handler_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_flow_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_flow_address
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_agreement_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_agreement_actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_saved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_saved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_saved

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_flow_address includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_address,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_handler_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_actual includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_agreement_actual]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_saved includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_saved,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_authenticated]
