-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial
import BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk
/-! The source completion gates consume root references rather than native root-valued tokens. Public pin, size and occupancy admission and stateful peer reservation retain their original order. Only a reached completion service consumes the reference and public initializer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup (Lookup)
variable {Encoded : Type} {m : Type → Type} [Monad m]

abbrev Reply (Encoded : Type) := RustM (Option (U64 × Encoded))
abbrev Finish (m : Type → Type) (Encoded : Type) :=
  pqxdh.ServerState → RegistrationNativeSecretWord.Key → RegistrationBoundKeySchedule.PublicInitial → m (Reply Encoded)

def afterOccupancy
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (reserve : m Bool) (finish : Finish m Encoded)
    (control : pqxdh.ServerState) (lookup : Lookup) (occupied : Bool) : m (Reply Encoded) :=
  match RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok pending) => do
      let hashed ← RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending
      match hashed with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok initial) => do
          let admitted ← reserve
          if admitted then finish control lookup.ready.reference initial else pure (.ok none)

def afterPin (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (reserve : m Bool) (present : U64 → m Bool) (finish : Finish m Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin)) : m (Reply Encoded) :=
  match result with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok .None => pure (.ok none)
  | .ok (.Some pin) => match RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok (.Err _) => pure (.ok none)
    | .ok (.Ok lookup) =>
        if RegistrationServerSdkSource.preflight application lookup.keyId then do
          let occupied ← present lookup.keyId
          afterOccupancy hash reserve finish control lookup occupied
        else pure (.ok none)

def complete (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (finish : Finish m Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8) : m (Reply Encoded) := do
  let current ← pin
  afterPin hash reserve present finish control ready application current

variable {n : Nat}

def sourceFinish (roots : Roots) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded) :
    Finish (StateT (RegistrationServerFrontendCompiler.State n) m) Encoded := fun control reference initial =>
  RegistrationNativePlatformCompletionSdk.fromInitial finish control
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial)

variable [LawfulMonad m]

theorem afterOccupancy_source (roots : Roots)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT (RegistrationServerFrontendCompiler.State n) m))
    (reserve : StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (control : pqxdh.ServerState) (lookup : Lookup) (occupied : Bool) :
    RegistrationNativePlatformCompletionSdk.afterOccupancy (RegistrationServerAdHash.runWith hash) reserve finish control
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native roots lookup) occupied =
      afterOccupancy hash reserve (sourceFinish roots finish) control lookup occupied := by
  unfold RegistrationNativePlatformCompletionSdk.afterOccupancy afterOccupancy
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume_source]
  cases outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok pending =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful]
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive_source, bind_map_left]
      apply bind_congr
      intro hashed
      cases hashed with
      | fail error | div => rfl
      | ok result => cases result <;> rfl

theorem afterPin_source (roots : Roots)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT (RegistrationServerFrontendCompiler.State n) m))
    (reserve : StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    RegistrationNativePlatformCompletionSdk.afterPin (RegistrationServerAdHash.runWith hash) reserve present finish control
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots ready) application result =
      afterPin hash reserve present (sourceFinish roots finish) control ready application result := by
  unfold RegistrationNativePlatformCompletionSdk.afterPin afterPin
  cases result with
  | fail error | div => rfl
  | ok pin =>
      cases pin with
      | none => rfl
      | some pin =>
          dsimp only
          rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin_source]
          cases obtained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
          | fail error | div => rfl
          | ok result =>
              cases result with
              | Err previous => rfl
              | Ok lookup =>
                  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
                    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
                    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.request_source]
                  split
                  · apply bind_congr
                    intro occupied
                    exact afterOccupancy_source roots hash reserve finish control lookup occupied
                  · rfl


theorem complete_source (roots : Roots)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT (RegistrationServerFrontendCompiler.State n) m))
    (pin : StateT (RegistrationServerFrontendCompiler.State n) m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (ready : Server) (application : Slice U8) (before : RegistrationServerFrontendCompiler.State n) :
    (RegistrationNativePlatformCompletionSdk.complete (RegistrationServerAdHash.runWith hash) pin reserve present finish
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots ready) application).run before =
      (complete hash pin reserve present (sourceFinish roots finish) before.control ready application).run before := by
  rw [RegistrationNativePlatformCompletionSdk.complete_run]
  unfold complete
  rw [StateT.run_bind]
  apply bind_congr
  intro current
  rw [afterPin_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete_source
