-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage
/-! The one-use Server frontend stores only control, pin, consumed identifiers and root references. All native World state is outside this executable state. A moved handle is cleared before cancellation, stored pin selection, public size/occupancy admission, actual AD hashing, reservation or the reference key-schedule service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (take)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply)
variable {m : Type → Type} [Monad m] {Encoded : Type}
abbrev State := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State Unit
abbrev Service (m : Type → Type) (Encoded : Type) :=
  pqxdh.ServerState → RegistrationNativeSecretWord.Key → RegistrationBoundKeySchedule.PublicInitial →
    m (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState))

def commit (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState))
    (before : State) : Reply Encoded × State :=
  match result with
  | .fail error => (.fail error, before)
  | .div => (.div, before)
  | .ok (.Err previous) => (.ok none, {before with control := previous})
  | .ok (.Ok published) => (.ok (some (published.key_id, published.encoded)), {before with control := published.control})

def finished (service : Service m Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (StateT State m) Encoded :=
  fun control reference initial => do
    let result ← StateT.lift (service control reference initial)
    fun before => pure (commit result before)

def complete (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (ready : Server) (application : Slice U8) : StateT State m (Reply Encoded) := fun before =>
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin before.pin)) (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
    (finished service) before.control ready application).run before

def build (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (handle : Nat) (application : Option (Slice U8)) : StateT State m (Reply Encoded) := fun before =>
  match take handle before with
  | (none, current) => pure (.ok none, current)
  | (some ready, current) => match application with
    | none => pure (.ok none, current)
    | some application => (complete hash pin reserve present service ready application).run current

theorem build_run
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : State) :
    (build hash pin reserve present service handle application).run before =
      match take handle before with
      | (none, current) => pure (.ok none, current)
      | (some ready, current) => match application with
        | none => pure (.ok none, current)
        | some application => (complete hash pin reserve present service ready application).run current := rfl

/-- Exact native commit updates only the public control field and preserves every reference capability and unrelated source World coordinate. -/
theorem commit_source [LawfulMonad m] {n : Nat} (roots : Roots) (nativeWorld : RegistrationServerRootCompiler.Local n)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) (before : State) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots (fun _ => nativeWorld)) <$>
      (pure (commit result before) : m (Reply Encoded × State)) =
      (RegistrationNativePlatformServerSdk.commit result).run
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots (fun _ => nativeWorld) before) := by
  rw [map_pure]
  cases result with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

theorem complete_run [LawfulMonad m]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (ready : Server) (application : Slice U8) (before : State) :
    (complete hash pin reserve present service ready application).run before = (do
      let current ← pin before.pin
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun keyId => StateT.lift (present keyId)) (finished service)
        before.control ready application current).run before) := by
  change (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin before.pin)) (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
    (finished service) before.control ready application).run before = _
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
  simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]

/-- Taking an unavailable or already consumed source handle performs no callback. -/
theorem build_taken (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : State)
    (taken : before.sessions[handle]? = some none) :
    (build hash pin reserve present service handle application).run before = pure (.ok none, before) := by
  simp only [build, take, taken, StateT.run]

/-- Raw conversion cancellation consumes the actual live handle before reaching any pin, allocator, reservation or key-schedule service. -/
theorem build_cancel (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (handle : Nat) (ready : Server) (before : State)
    (live : before.sessions[handle]? = some (some ready)) :
    (build hash pin reserve present service handle none).run before =
      pure (.ok none, {before with sessions := before.sessions.set handle none}) := by
  simp only [build, take, live, StateT.run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_taken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_cancel
