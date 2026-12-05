-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame
/-! The Build roster frame under the actual stateful native World interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (State Service)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply)
variable {I World Platform Encoded : Type} {spec : OracleSpec I}
private abbrev M (World Platform : Type) (spec : OracleSpec I) := StateT World (StateT Platform (OracleComp spec))

private theorem afterHash_sessions (reserve : M World Platform spec Bool) (service : Service (M World Platform spec) Encoded)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (answer : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))
    (before : State) (previous : World) (platform : Platform) (result : ((Reply Encoded × State) × World) × Platform)
    (supported : result ∈ support ((((match answer with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok initial) => do
        let allowed ← StateT.lift reserve
        if allowed then RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control lookup.ready.reference initial
        else pure (.ok none) : StateT State (M World Platform spec) (Reply Encoded)).run before).run previous).run platform)) :
    result.1.1.2.sessions = before.sessions := by
  cases answer with
  | fail error | div => simp only [StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
  | ok answer => cases answer with
    | Err previous => simp only [StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
    | Ok initial =>
      simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, mem_support_bind_iff] at supported
      obtain ⟨allowed, _, supported⟩ := supported
      cases allowedEq : allowed.1.1 with
      | false => simp only [allowedEq, Bool.false_eq_true, ite_false, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
      | true =>
        simp only [allowedEq, ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
          StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, mem_support_bind_iff] at supported
        obtain ⟨published, _, supported⟩ := supported
        change result ∈ support (pure ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit published.1.1 before, published.1.2), published.2)) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrame.commit_sessions published.1.1 before

private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

private theorem map_apply {T A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT T m A) (before : T) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem derive_lift (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (M World Platform spec))
    (pending : RegistrationBoundKeySchedule.PublicAd) (before : State) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive (fun request => StateT.lift (hash request)) pending).run before =
      (fun result => (result, before)) <$> RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  cases selected : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request <;>
    simp [selected, StateT.run, pure_apply, map_apply, StateT.lift, bind_pure_comp, Functor.map_map]

private theorem occupancy_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (M World Platform spec))
    (reserve : M World Platform spec Bool) (service : Service (M World Platform spec) Encoded)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (before : State) (previous : World) (platform : Platform) (result : ((Reply Encoded × State) × World) × Platform)
    (supported : result ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      (fun request => StateT.lift (hash request)) (StateT.lift reserve)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control lookup occupied).run before).run previous).run platform)) :
    result.1.1.2.sessions = before.sessions := by
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported; rfl
  | ok outcome => cases outcome with
    | Err previous =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported; rfl
    | Ok pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed,
        StateT.run_bind, derive_lift, bind_map_left, mem_support_bind_iff] at supported
      obtain ⟨hashed, _, continuation⟩ := supported
      exact afterHash_sessions reserve service control lookup hashed.1.1 before hashed.1.2 hashed.2 result continuation

private theorem pin_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (M World Platform spec))
    (reserve : M World Platform spec Bool) (present : U64 → M World Platform spec Bool) (service : Service (M World Platform spec) Encoded)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : State) (previous : World) (platform : Platform) (result : ((Reply Encoded × State) × World) × Platform)
    (supported : result ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun id => StateT.lift (present id))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control ready application pin).run before).run previous).run platform)) :
    result.1.1.2.sessions = before.sessions := by
  cases pin with
  | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
  | ok selected => cases selected with
    | none => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
    | some selected =>
      cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control selected ready application with
      | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
      | ok answer => cases answer with
        | Err previous => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; rfl
        | Ok lookup =>
          by_cases admissible : RegistrationServerSdkSource.preflight application lookup.keyId
          · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, admissible, ite_true,
              StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, mem_support_bind_iff] at supported
            obtain ⟨occupied, _, continuation⟩ := supported
            exact occupancy_sessions hash reserve service control lookup occupied.1.1 before occupied.1.2 occupied.2 result continuation
          · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, began, admissible] at supported
            cases supported; rfl

/-- Actual stateful Build preserves exactly the reference roster left by the one-use take. -/
theorem build_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (M World Platform spec))
    (pin : session.ServerAuthenticationPin → M World Platform spec (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : M World Platform spec Bool) (present : U64 → M World Platform spec Bool) (service : Service (M World Platform spec) Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : State) (previous : World) (platform : Platform)
    (result : ((Reply Encoded × State) × World) × Platform)
    (supported : result ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run before).run previous).run platform)) :
    result.1.1.2.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build] at supported
  rcases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with ⟨selected, current⟩
  cases selected with
  | none => simp only [taken] at supported; cases supported; rfl
  | some ready => cases application with
    | none => simp only [taken] at supported; cases supported; rfl
    | some application =>
      simp only [taken] at supported ⊢
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete] at supported
      change result ∈ support ((((StateT.lift (pin current.pin) >>= fun selectedPin =>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
          (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun id => StateT.lift (present id))
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
          current.control ready application selectedPin).run current).run previous).run platform) at supported
      simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, mem_support_bind_iff] at supported
      obtain ⟨pinned, _, continuation⟩ := supported
      exact pin_sessions hash reserve present service current.control ready application pinned.1.1 current pinned.1.2 pinned.2 result continuation

/-- All tokens surviving the actual stateful Build still refer to the same private memo. -/
theorem build_referenced
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (M World Platform spec))
    (pin : session.ServerAuthenticationPin → M World Platform spec (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : M World Platform spec Bool) (present : U64 → M World Platform spec Bool) (service : Service (M World Platform spec) Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : State) (previous : World) (platform : Platform)
    (result : ((Reply Encoded × State) × World) × Platform)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before)
    (supported : result ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run before).run previous).run platform)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo result.1.1.2 := by
  intro ready found
  apply (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take memo handle before prior).1 ready
  rw [← build_sessions hash pin reserve present service handle application before previous platform result supported]
  exact found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform.build_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform.build_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform.build_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform.build_referenced
