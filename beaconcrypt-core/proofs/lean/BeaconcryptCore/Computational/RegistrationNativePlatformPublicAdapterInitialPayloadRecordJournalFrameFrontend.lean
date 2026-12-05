-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend
/-! The actual frontend projection clears only the fine request journal. All owner phases and applications, credentials, server handles, receipts, platform state and the private nonce-stop bit are retained. Local source frame laws are transported through the actual owner/environment/platform repacking. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
variable {source : RegistrationNativeMldsa.Source} {P E A B I KemSK : Type} {base : OracleSpec I} {n : Nat}

def publicProject (before : RegistrationNativePublicFrontend.State source) : RegistrationNativePublicFrontend.State source :=
  { before with environment := erase before.environment }

def project (before : RegistrationNativePlatformPublicFrontend.State source P) : RegistrationNativePlatformPublicFrontend.State source P :=
  (publicProject before.1, before.2)

def initialProject (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P := (project before.1, before.2)

theorem project_idem (before : RegistrationNativePlatformPublicFrontend.State source P) : project (project before) = project before := rfl

theorem initial_idem (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) : initialProject (initialProject before) = initialProject before := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- The actual public owner/environment/platform repacking preserves both projected poststates. -/
theorem beacon_source (work : RegistrationNativePlatformPublicOwners.M source RegistrationServerRoleBackend.State
    (RegistrationNativePlatformPublicFrontend.Base n KemSK P) A) (framed : Frame work)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.beacon work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.beacon work).run (project before) := by
  have same := congrArg (fun action : RegistrationNativePlatformPublicFrontend.Base n KemSK P
      ((A × RegistrationNativePublicOwners.State source) × RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) =>
    (fun result => (result.1.1.1, ({before.1 with beacons := result.1.1.2, environment := result.1.2}, result.2))) <$>
      action.run before.2) (framed before.1.beacons before.1.environment)
  simpa only [RegistrationNativePlatformPublicFrontend.beacon, StateT.run, map_apply, Functor.map_map,
    Prod.map, id_eq, observe, project, publicProject] using same

/-- Lowering the entire exact local source AST retains the same journal quotient. -/
theorem execute_source (work : RegistrationNativePlatformPublicFrontend.LocalM n KemSK P source A)
    (before : RegistrationNativePlatformPublicFrontend.State source P)
    (framed : Prod.map id project <$> work.run before = Prod.map id project <$> work.run (project before)) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal work).run (project before) := by
  have same := congrArg (simulateQ RegistrationNativePlatformPublicFrontend.embedLocal) framed
  simpa only [RegistrationNativePlatformPublicFrontend.executeLocal, StateT.run, simulateQ_map] using same

theorem reply_source (convert : A → B) (work : RegistrationNativePlatformPublicFrontend.LocalM n KemSK P source A)
    (before : RegistrationNativePlatformPublicFrontend.State source P)
    (framed : Prod.map id project <$> work.run before = Prod.map id project <$> work.run (project before)) :
    Prod.map id project <$> (convert <$> work).run before = Prod.map id project <$> (convert <$> work).run (project before) := by
  have same := congrArg (Functor.map (Prod.map convert id)) framed
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using same

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reservePeer : StateT P ProbComp Bool)

attribute [local irreducible] RegistrationNativePlatformServerFrontendCompiler.target
  RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build

/-- Original source Build reads receipts and server state and resets the fine journal on every returned branch. -/
theorem build_source (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.build (n := n) setup sign view failure allocation erased helper writer reservePeer handle application source).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reservePeer handle application source).run (project before) := rfl

/-- The literal masked Build has the same source journal reset and retains every other coordinate, including the stop bit. -/
theorem masked_build_source (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$> (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run before =
      Prod.map id initialProject <$> (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run (initialProject before) := rfl

omit primitive in
/-- The entire actual masked Finish inherits its closed source journal frame through owner lookup and lower interpretation. -/
theorem masked_finish_source (wire : RegistrationNativeWire.Wire) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$> (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) setup wire source selectedSlot knownKeys index packet).run before =
      Prod.map id initialProject <$> (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run (initialProject before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run,
    initialProject, project, publicProject]
  cases found : before.1.1.beacons[index]? with
  | none => simp only [map_pure, Prod.map, id_eq, initialProject, project, publicProject, erase_idem]
  | some owner =>
    have same := congrArg (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup owner.scalar))
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.finish_frame (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        setup wire selectedSlot knownKeys packet owner.view before.1.1.environment)
    have packed := congrArg (Functor.map (fun result => (result.1.1,
      (({before.1.1 with beacons := before.1.1.beacons.set index {owner with view := result.1.2}, environment := result.2},before.1.2),before.2)))) same
    simpa only [StateT.run, simulateQ_map, Functor.map_map, Prod.map, id_eq,
      initialProject, project, publicProject, observe, found] using packed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project_idem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.initial_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.initial_idem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.beacon_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.execute_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.execute_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.reply_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.reply_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.build_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_build_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_finish_source
