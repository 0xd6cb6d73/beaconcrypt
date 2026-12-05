-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource
/-! The reference-only Build controller never creates or changes other Server session references. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (State Service)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply)
variable {I Encoded : Type} {spec : OracleSpec I}

private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

private theorem map_apply {T A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT T m A) (before : T) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- Commit changes at most the Server control and leaves every one-use reference unchanged. -/
theorem commit_sessions (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) (before : State) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result before).2.sessions = before.sessions := by
  cases result with
  | fail error | div => rfl
  | ok outcome => cases outcome <;> rfl

/-- Lifting the actual public AD-hash initializer cannot alter the private reference frontend state. -/
theorem derive_lift (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (pending : RegistrationBoundKeySchedule.PublicAd) (before : State) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive (fun request => StateT.lift (hash request)) pending).run before =
      (fun result => (result, before)) <$> RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  cases selected : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request <;>
    simp [selected, StateT.run, pure_apply, map_apply, StateT.lift, bind_pure_comp, Functor.map_map]


/-- Every occupancy/hash/reservation/finish branch preserves the reference roster. -/
theorem afterOccupancy_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (reserve : OracleComp spec Bool) (service : Service (OracleComp spec) Encoded)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (before after : State) (reply : Reply Encoded)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      (fun request => StateT.lift (hash request)) (StateT.lift reserve)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control lookup occupied).run before)) :
    after.sessions = before.sessions := by
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | ok outcome =>
    cases outcome with
    | Err previous =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed,
        StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      rfl
    | Ok pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed,
        StateT.run_bind, derive_lift, bind_map_left, mem_support_bind_iff] at supported
      obtain ⟨hashed, _, continued⟩ := supported
      cases hashed with
      | fail error | div =>
        simp only [StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
        rfl
      | ok value =>
        cases value with
        | Err previous =>
          simp only [StateT.run_pure, mem_support_pure_iff] at continued
          cases continued
          rfl
        | Ok initial =>
          simp only [StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at continued
          obtain ⟨⟨admitted, middle⟩, reserved, rest⟩ := continued
          obtain ⟨draw, _, same⟩ := reserved
          simp only [mem_support_pure_iff, Prod.mk.injEq] at same
          rcases same with ⟨rfl, rfl⟩
          cases admitted with
          | false => simp only [Bool.false_eq_true, ite_false, StateT.run_pure, mem_support_pure_iff] at rest; cases rest; rfl
          | true =>
            simp only [ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
              StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at rest
            obtain ⟨⟨published, intermediate⟩, publication, returned⟩ := rest
            obtain ⟨draw, _, same⟩ := publication
            simp only [mem_support_pure_iff, Prod.mk.injEq] at same
            rcases same with ⟨rfl, rfl⟩
            simp only [StateT.run, mem_support_pure_iff] at returned
            cases published with
            | fail error | div => cases returned; rfl
            | ok outcome => cases outcome <;> cases returned <;> rfl

/-- Pin, preflight and occupancy preserve every other private session reference. -/
theorem afterPin_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (reserve : OracleComp spec Bool) (present : U64 → OracleComp spec Bool) (service : Service (OracleComp spec) Encoded)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : State) (reply : Reply Encoded)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun id => StateT.lift (present id))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control ready application pin).run before)) :
    after.sessions = before.sessions := by
  cases pin with
  | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
  | ok selected =>
    cases selected with
    | none => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
    | some selected =>
      cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control selected ready application with
      | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
      | ok result =>
        cases result with
        | Err previous => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
        | Ok lookup =>
          by_cases admissible : RegistrationServerSdkSource.preflight application lookup.keyId
          · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, admissible, ite_true, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at supported
            obtain ⟨⟨occupied, current⟩, seen, continuation⟩ := supported
            obtain ⟨draw, _, same⟩ := seen
            simp only [mem_support_pure_iff, Prod.mk.injEq] at same
            rcases same with ⟨rfl, rfl⟩
            exact afterOccupancy_sessions hash reserve service control lookup occupied _ after reply continuation
          · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, admissible] at supported
            cases supported
            rfl

/-- Completion retains the complete incoming private roster on every outcome. -/
theorem complete_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (pin : session.ServerAuthenticationPin → OracleComp spec (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : OracleComp spec Bool) (present : U64 → OracleComp spec Bool) (service : Service (OracleComp spec) Encoded)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (before after : State) (reply : Reply Encoded)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service ready application).run before)) : after.sessions = before.sessions := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete] at supported
  change (reply, after) ∈ support ((StateT.lift (pin before.pin) >>= fun current =>
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun id => StateT.lift (present id))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) before.control ready application current).run before) at supported
  simp only [StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at supported
  obtain ⟨⟨selected, current⟩, sampled, continuation⟩ := supported
  obtain ⟨draw, _, same⟩ := sampled
  simp only [mem_support_pure_iff, Prod.mk.injEq] at same
  rcases same with ⟨rfl, rfl⟩
  exact afterPin_sessions hash reserve present service _ ready application selected _ after reply continuation

/-- Build changes only the explicitly consumed handle; no other token is created or erased. -/
theorem build_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (pin : session.ServerAuthenticationPin → OracleComp spec (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : OracleComp spec Bool) (present : U64 → OracleComp spec Bool) (service : Service (OracleComp spec) Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before after : State) (reply : Reply Encoded)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run before)) :
    after.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build] at supported
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk ready current =>
    cases ready with
    | none => simp only [taken, mem_support_pure_iff] at supported; cases supported; rfl
    | some ready =>
      cases application with
      | none => simp only [taken, mem_support_pure_iff] at supported; cases supported; rfl
      | some application =>
        simp only [taken] at supported ⊢
        exact complete_sessions hash pin reserve present service ready application current after reply supported

/-- Every token surviving Build still refers to the same actual private root memo. -/
theorem build_referenced
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (OracleComp spec))
    (pin : session.ServerAuthenticationPin → OracleComp spec (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : OracleComp spec Bool) (present : U64 → OracleComp spec Bool) (service : Service (OracleComp spec) Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before after : State) (reply : Reply Encoded)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo after := by
  intro ready found
  apply (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take memo handle before prior).1 ready
  rw [← build_sessions hash pin reserve present service handle application before after reply supported]
  exact found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.commit_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.commit_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.derive_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.derive_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.afterOccupancy_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.afterOccupancy_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.afterPin_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.afterPin_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.complete_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.complete_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.build_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.build_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.build_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.build_referenced
