-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend
/-! The compiled public frontend retains an initial application only inside an already established Beacon phase. This quotient removes that stored copy while preserving every owner handle, phase tag, credential, server, environment and platform coordinate. New completion outputs are projected after execution rather than forced to use a fixed replacement application. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
open RegistrationNativeBeaconFrontend (Phase)
variable {source : RegistrationNativeMldsa.Source} {P E A : Type} {n : Nat} {KemSK : Type}

def phase : Phase → Phase
  | .established completed => .established { completed with application := Slice.new U8 }
  | other => other

def selected (owner : RegistrationBeaconReferenceCompiler.SelectedOwner source) : RegistrationBeaconReferenceCompiler.SelectedOwner source :=
  { owner with phase := phase owner.phase }

def owner (before : RegistrationNativePublicOwners.Owner source) : RegistrationNativePublicOwners.Owner source :=
  { before with view := selected before.view }

def nativeOwner (before : RegistrationNativeBeaconFrontend.Owner source) : RegistrationNativeBeaconFrontend.Owner source :=
  { before with phase := phase before.phase }

def frontend (before : RegistrationNativePublicFrontend.State source) : RegistrationNativePublicFrontend.State source :=
  { before with beacons := before.beacons.map owner }

def project (before : RegistrationNativePlatformPublicFrontend.State source P) : RegistrationNativePlatformPublicFrontend.State source P :=
  (frontend before.1, before.2)

def initialProject (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P := (project before.1, before.2)

/-- The quotient is applied only after a source observation and is idempotent. -/
theorem phase_idem (before : Phase) : phase (phase before) = phase before := by cases before <;> rfl

/-- Native source owner handles and all fields except the completed application survive restoration literally. -/
theorem restore_owner (before : RegistrationNativePublicOwners.Owner source) :
    RegistrationNativePublicOwners.restore (owner before) = nativeOwner (RegistrationNativePublicOwners.restore before) := rfl

private theorem owner_idem (before : RegistrationNativePublicOwners.Owner source) : owner (owner before) = owner before := by
  simp only [owner, selected, phase_idem]

private theorem owner_worldOwner (before : RegistrationNativePublicOwners.Owner source) : (owner before).view.worldOwner = before.view.worldOwner := rfl

/-- Applying the source observer repeatedly retains the exact same frontend, environment and platform state. -/
theorem project_idem (before : RegistrationNativePlatformPublicFrontend.State source P) : project (project before) = project before := by
  simp only [project, frontend, List.map_map, Function.comp_def, owner_idem]

/-- The literal public record routes inspect only the retained owner-to-World handle. Stored completed applications cannot change any source result or allocator/platform effect. -/
theorem record_source
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicFrontend.record (n := n) (KemSK := KemSK) reserve query).run before =
      Prod.map id project <$>
        (RegistrationNativePlatformPublicFrontend.record reserve query).run (project before) := by
  rcases query with (send | raw) | ⟨index, command⟩
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, map_bind, map_pure, project, frontend,
      Prod.map, id_eq, List.map_map, Function.comp_def, owner_idem]
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, frontend,
      Functor.map_map, Prod.map, id_eq, List.map_map, Function.comp_def, owner_idem]
  · cases command with
    | inl plaintext =>
      simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, frontend, List.getElem?_map]
      cases found : before.1.beacons[index]? with
      | none => simp only [Option.map_none, map_pure, Prod.map, id_eq, project, frontend, List.map_map, Function.comp_def, owner_idem]
      | some current =>
        simp only [Option.map_some, owner_worldOwner, map_bind, map_pure, Prod.map, id_eq,
          project, frontend, List.map_map, Function.comp_def, owner_idem]
    | inr raw =>
      simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, frontend, List.getElem?_map]
      cases found : before.1.beacons[index]? with
      | none => simp only [Option.map_none, map_pure, Prod.map, id_eq, project, frontend, List.map_map, Function.comp_def, owner_idem]
      | some current =>
        simp only [Option.map_some, owner_worldOwner, Functor.map_map, Prod.map, id_eq,
          project, frontend, List.map_map, Function.comp_def, owner_idem]

/-- Server-side source work cannot inspect the stored application in any Beacon owner and retains the exact platform/environment execution. -/
theorem server_open_source
    (work : RegistrationNativePlatformServerReferenceAccept.PublicM
      (RegistrationNativePlatformPublicFrontend.Base n KemSK P) A)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.serverOpen work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.serverOpen work).run (project before) := by
  simp only [RegistrationNativePlatformPublicFrontend.serverOpen, StateT.run,
    Functor.map_map, Prod.map, id_eq, project, frontend, List.map_map, Function.comp_def, owner_idem]

/-- Embedding an actual local source callback into the full frontend preserves its already proved application quotient. -/
theorem execute_local_source
    (work : RegistrationNativePlatformPublicFrontend.LocalM n KemSK P source A)
    (before : RegistrationNativePlatformPublicFrontend.State source P)
    (localFrame : Prod.map id project <$> work.run before = Prod.map id project <$> work.run (project before)) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal work).run (project before) := by
  have actual := congrArg (simulateQ RegistrationNativePlatformPublicFrontend.embedLocal) localFrame
  simpa only [RegistrationNativePlatformPublicFrontend.executeLocal, StateT.run, simulateQ_map] using actual

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The literal source Server build uses the same server control, signing receipts and platform state when earlier Beacon applications are forgotten. -/
theorem build_source {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.build (n := n) setup sign view failure allocation erased helper writer
      reserve handle application source).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer
        reserve handle application source).run (project before) := by
  simp only [RegistrationNativePlatformPublicFrontend.build, StateT.run,
    Functor.map_map, Prod.map, id_eq, project, frontend, List.map_map, Function.comp_def, owner_idem]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.restore_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.restore_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.project_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.project_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.server_open_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.server_open_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.execute_local_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.execute_local_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.build_source
