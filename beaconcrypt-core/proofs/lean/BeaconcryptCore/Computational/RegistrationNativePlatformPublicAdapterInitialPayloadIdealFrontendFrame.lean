-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame
/-! Complete current frontend callbacks inherit the actual owner application quotient while retaining all Server, environment and platform fields. Both poststates are observed, so newly completed private applications remain legitimate source outputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
variable {source : RegistrationNativeMldsa.Source} {P E A : Type} {n : Nat} {KemSK I : Type} {base : OracleSpec I}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem owner_idem (before : RegistrationNativePublicOwners.Owner source) : owner (owner before) = owner before := by
  simp only [owner, selected, phase_idem]

/-- The literal frontend owner embedding retains the proved source frame, including its whole underlying platform/oracle computation. -/
theorem beacon_source
    (work : RegistrationNativePlatformPublicOwners.M source RegistrationServerRoleBackend.State
      (RegistrationNativePlatformPublicFrontend.Base n KemSK P) A)
    (framed : RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.Frame work)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.beacon work).run before =
      (RegistrationNativePlatformPublicFrontend.beacon work).run (project before) := by
  have actual := congrFun (framed before.1.beacons before.1.environment) before.2
  simp only [map_apply] at actual
  have transported := congrArg (fun action =>
    (fun result => (result.1.1.1, ({ before.1 with beacons := result.1.1.2, environment := result.1.2 }, result.2))) <$> action) actual
  simpa only [RegistrationNativePlatformPublicFrontend.beacon, StateT.run, StateT.run_map,
    Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.observe,
    project, frontend, Prod.map, id_eq] using transported

private theorem owner_scalar (before : RegistrationNativePublicOwners.Owner source) : (owner before).scalar = before.scalar := rfl
private theorem owner_view (before : RegistrationNativePublicOwners.Owner source) : (owner before).view = selected before.view := rfl
private theorem owner_set (before : RegistrationNativePublicOwners.Owner source)
    (next : RegistrationBeaconReferenceCompiler.SelectedOwner source) :
    owner { before with view := next } = { owner before with view := selected next } := rfl

/-- Literal public owner lookup, ordinary scalar routing, original preparation and the complete masked Finish retain the same application-erased frontend on both poststates. -/
theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (index : Nat)
    (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) setup wire source selectedSlot knownKeys index packet).run before =
      Prod.map id initialProject <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run (initialProject before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run,
    initialProject, project, frontend, List.getElem?_map]
  cases found : before.1.1.beacons[index]? with
  | none =>
    simp only [Option.map_none, map_pure, Prod.map, id_eq, initialProject, project, frontend,
      List.map_map, Function.comp_def, owner_idem]
  | some current =>
    simp only [Option.map_some, owner_scalar, owner_view]
    have actual := congrArg (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup current.scalar))
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.stage_source (n := n) setup wire selectedSlot knownKeys
        packet current.view before.1.1.environment)
    simp only [simulateQ_map] at actual
    have transported := congrArg (fun action =>
      (fun result => (result.1.1,
        (({ before.1.1 with beacons := (before.1.1.beacons.map owner).set index { owner current with view := result.1.2 }, environment := result.2 }, before.1.2), before.2))) <$> action) actual
    simpa only [StateT.run, Functor.map_map, Prod.map, id_eq, initialProject, project, frontend,
      List.map_set, List.map_map, Function.comp_def, owner_idem, owner_set,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.observe] using transported

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The actual masked Server Build never reads Beacon applications and preserves the exact native signing-receipt and platform states in both observed executions. -/
theorem build_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) setup source sign view failure allocation reserve erased
        helper writer selectedSlot knownKeys placeholder handle application).run before =
      Prod.map id initialProject <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup source sign view failure allocation reserve erased
          helper writer selectedSlot knownKeys placeholder handle application).run (initialProject before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run,
    simulateQ_map, Functor.map_map, Prod.map, id_eq, initialProject, project, frontend,
    List.map_map, Function.comp_def, owner_idem]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.beacon_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.finish_source
