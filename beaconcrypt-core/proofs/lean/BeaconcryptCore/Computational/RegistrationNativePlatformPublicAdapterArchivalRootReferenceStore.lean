-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent
import BeaconcryptCore.Computational.RegistrationServerReferenceSourceRetain
/-! Persistent one-use Server storage holds root-free reference capabilities. Retention and take preserve the exact source replay set, optional handles and complete unrelated World state. A private interpretation alone restores each native root; World interpretation is a separate functional parameter, allowing the opaque-chain World rather than a valued source snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain (native)
variable {n : Nat} {World : Type}

structure State (World : Type) where
  control : pqxdh.ServerState
  pin : session.ServerAuthenticationPin
  consumed : RegistrationReplaySchedule.State
  sessions : List (Option Server)
  world : World

def token (roots : Roots) (ready : Server) : peer.ConsumedRegistration := ⟨native roots ready⟩

def restore (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n) (before : State World) :
    RegistrationServerFrontendCompiler.State n :=
  ⟨before.control, before.pin, before.consumed, before.sessions.map (Option.map (token roots)), render before.world⟩

def zeroRoots : Roots := fun _ => Array.repeat 32#usize 0#u8

def retain (ready : Server) (before : State World) : RustM (Option Nat × State World) :=
  match RegistrationReplaySchedule.consume (native zeroRoots ready) before.consumed with
  | .fail error => .fail error
  | .div => .div
  | .ok (.None, history) => .ok (none, {before with consumed := history})
  | .ok (.Some _, history) => .ok (some before.sessions.length,
      {before with consumed := history, sessions := before.sessions ++ [some ready]})

def take (handle : Nat) (before : State World) : Option Server × State World :=
  match before.sessions[handle]? with
  | none => (none, before)
  | some none => (none, before)
  | some (some ready) => (some ready, {before with sessions := before.sessions.set handle none})

/-- Every original source token retains its actual binding and replay identifier, while the private root is supplied only by interpretation. -/
theorem token_fields (roots : Roots) (ready : Server) :
    (token roots ready).agreement.pending = ready.agreement.pending ∧
    (token roots ready).agreement.binding = ready.agreement.binding ∧
    (token roots ready).agreement.root.bytes = roots ready.reference := ⟨rfl, rfl, rfl⟩

/-- Literal one-use handle consumption commutes with full source restoration, including missing, consumed and cancelled handles and all unrelated World state. -/
theorem take_source (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n)
    (handle : Nat) (before : State World) :
    Prod.map (Option.map (token roots)) (restore roots render) (take handle before) =
      RegistrationServerSdkSource.take handle (restore roots render before) := by
  simp only [take, RegistrationServerSdkSource.take, restore, List.getElem?_map]
  cases found : before.sessions[handle]? with
  | none => rfl
  | some entry => cases entry with
    | none => rfl
    | some ready => simp only [Option.map_some, Prod.map, restore, List.map_set, Option.map_none]

/-- Original native replay insertion and successful handle allocation execute exactly from reference storage for every root value, including repeated-registration refusal. No identity/input/root injectivity is assumed. -/
theorem retain_source (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n)
    (ready : Server) (before : State World) :
    (fun result => (result.1, restore roots render result.2)) <$> retain ready before =
      (match RegistrationReplaySchedule.consume (native roots ready) before.consumed with
      | .fail error => .fail error
      | .div => .div
      | .ok (.None, history) => .ok (none, {restore roots render before with consumed := history})
      | .ok (.Some consumed, history) => .ok (some (restore roots render before).sessions.length,
          {restore roots render before with
            consumed := history
            sessions := (restore roots render before).sessions ++ [some consumed]})) := by
  by_cases present : before.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = true
  · simp only [retain, RegistrationReplaySchedule.consume_replayed (native zeroRoots ready) before.consumed present,
      RegistrationReplaySchedule.consume_replayed (native roots ready) before.consumed present,
      RawCtxMaterialInterpretation.rust_map_ok, restore]
  · have absent : before.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = false := Bool.eq_false_iff.mpr present
    simp only [retain, RegistrationReplaySchedule.consume_fresh (native zeroRoots ready) before.consumed absent,
      RegistrationReplaySchedule.consume_fresh (native roots ready) before.consumed absent,
      RawCtxMaterialInterpretation.rust_map_ok, restore, List.length_map,
      List.map_append, List.map_cons, List.map_nil, Option.map_some, token]
    rfl

def retained (ready : Server) : StateT (State World) ProbComp (RustM (Option Nat)) := fun before =>
  match retain ready before with
  | .fail error => pure (.fail error, before)
  | .div => pure (.div, before)
  | .ok (reply, after) => pure (.ok reply, after)

/-- Root-reference storage executes the actual native SDK retention operation and preserves its full source poststate; only the mathematical renderer receives root values. -/
theorem native_retain (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n)
    (ready : Server) (before : State World) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) :
    Prod.map id (restore roots render) <$> (retained ready).run before =
      (RegistrationServerNativeSource.retain created (native roots ready)).run (restore roots render before) := by
  by_cases present : before.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = true
  · simp only [retained, retain,
      RegistrationReplaySchedule.consume_replayed (native zeroRoots ready) before.consumed present,
      RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
      RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
      restore,
      RegistrationReplaySchedule.consume_replayed (native roots ready) before.consumed present,
      StateT.run, map_pure]
    rfl
  · have absent : before.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = false := Bool.eq_false_iff.mpr present
    simp only [retained, retain,
      RegistrationReplaySchedule.consume_fresh (native zeroRoots ready) before.consumed absent,
      RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
      RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
      restore,
      RegistrationReplaySchedule.consume_fresh (native roots ready) before.consumed absent,
      StateT.run, map_pure, List.length_map]
    simp only [Prod.map_def, id_eq, restore, List.map_append, List.map_cons, List.map_nil, Option.map_some, token]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain
