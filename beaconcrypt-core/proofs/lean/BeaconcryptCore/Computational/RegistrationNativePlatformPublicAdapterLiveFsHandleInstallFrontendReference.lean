-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallFrontendNative
/-! Token take commutes with the local frontend lens. The actual completion lookup preserves the captured token reference, so every later dynamic completion uses that same reference even across admission refusal and Rust failure paths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- Local token take clears exactly the same reference slot as the persistent store take, retaining all other frontend fields. -/
theorem take_frontend {n : Nat} (token : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n)) :
    Prod.map id frontendPartH (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token before) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before) := by
  cases found : before.sessions[token]? with
  | none => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPartH, found]; rfl
  | some value => cases value <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPartH, found] <;> rfl

private theorem lookup_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application = .ok (.Ok lookup)) :
    lookup.ready = ready := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin at began
  cases next : pqxdh.server_next_key_id control with
  | fail error | div =>
      simp only [next, bind_tc_fail, bind_tc_div] at began
      cases began
  | ok value => cases value with
    | Err previous =>
        simp only [next, bind_tc_ok] at began
        cases began
    | Ok key =>
        simp only [next, bind_tc_ok] at began
        cases began
        rfl

section FixedReference
variable {m : Type → Type} [Monad m] [LawfulMonad m] {Encoded : Type}
variable
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (reserve : m Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish m Encoded)

omit [LawfulMonad m] in
private theorem occupancy_reference (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve
        (fun control _ initial => finish control lookup.ready.reference initial) control lookup occupied := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok pending =>
        apply bind_congr
        intro hashed
        cases hashed with
        | fail error | div => rfl
        | ok value => cases value <;> rfl

omit [LawfulMonad m] in
private theorem pin_reference (present : U64 → m Bool) (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present
        (fun control _ initial => finish control ready.reference initial) control ready application result := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error | div => rfl
  | ok value => cases value with
    | none => rfl
    | some pin =>
        dsimp only
        cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
        | fail error | div => rfl
        | ok value => cases value with
          | Err previous => rfl
          | Ok lookup =>
              dsimp only
              have same := lookup_ready control pin ready application lookup began
              split
              · apply bind_congr
                intro occupied
                have fixed := occupancy_reference hash reserve finish control lookup occupied
                simpa only [same] using fixed
              · rfl
end FixedReference

/-- The unchanged complete frontend always invokes its service with the captured taken token reference, on every path that reaches that service. -/
theorem complete_fixed_reference {m : Type → Type} [Monad m] [LawfulMonad m] {Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service m Encoded)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present
        (fun control _ initial => service control ready.reference initial) ready application := by
  funext before
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
  simp only [StateT.run_bind]
  apply bind_congr
  intro current
  have fixed := pin_reference
    (fun request => StateT.lift (hash request)) (StateT.lift reserve)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    (fun key => StateT.lift (present key)) before.control ready application current.1
  exact congrArg (fun work => work.run current.2) fixed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.take_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.take_frontend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_fixed_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_fixed_reference
