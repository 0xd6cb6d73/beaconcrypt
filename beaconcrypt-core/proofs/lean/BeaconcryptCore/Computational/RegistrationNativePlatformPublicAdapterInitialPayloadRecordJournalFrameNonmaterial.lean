-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer
/-! All actual nonmaterial public callbacks preserve the both-poststate fine journal quotient. This syntactic interface excludes Build/Finish because the masked frontend supplies those two actual callbacks separately; no source-run or confidentiality premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend
variable {P E A I KemSK : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl

private theorem modify_apply {S : Type} {m : Type → Type} [Monad m] (change : S → S) (before : S) :
    (modify change : StateT S m Unit) before = pure ((), change before) := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- Server owner/environment repacking retains all platform effects and projects only the fine journal. -/
theorem server_source (work : RegistrationNativePlatformServerReferenceAccept.PublicM
    (RegistrationNativePlatformPublicFrontend.Base n KemSK P) A) (framed : Frame work)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.serverOpen work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.serverOpen work).run (project before) := by
  have same := congrArg (fun action : RegistrationNativePlatformPublicFrontend.Base n KemSK P
      ((A × RegistrationServerMaterialFrontend.State) × RegistrationServerReferenceCompiler.Environment) =>
    (fun result => (result.1.1.1, ({before.1 with server := result.1.1.2, environment := result.1.2}, result.2))) <$>
      action.run before.2) (framed before.1.server before.1.environment)
  simpa only [RegistrationNativePlatformPublicFrontend.serverOpen, StateT.run, map_apply, Functor.map_map,
    Prod.map, id_eq, observe, project, publicProject] using same

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

theorem create_source (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.create edPin mlPin keyId))).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.create edPin mlPin keyId))).run (project before) := by
  apply execute_source
  exact beacon_source _
    (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.create_frame _ setup selectedOwner publicPrekey edPin mlPin keyId) before

theorem bundle_source (index : Nat) (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.bundle index))).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.bundle index))).run (project before) := by
  apply execute_source
  apply reply_source
  exact beacon_source _
    (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.public_bundle_frame _ _ setup selectedOwner publicPrekey index) before

/-- Actual pin/authentication/replay/reserve/indexed-collector behavior is retained with the same literal parsed-accept ordinal. -/
theorem accept_source (packet : registration.InitPacket) (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet))).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet))).run (project before) := by
  have framedServer := server_source (n := n) (P := P) (source := source)
    (RegistrationNativePlatformServerOpenControl.accept
      (RegistrationNativePlatformPublicFrontend.localHandler (n := n) (KemSK := KemSK) (Platform := P) (decide (before.1.parsedAccepts = selectedAccept)))
      (RegistrationNativePlatformPublicFrontend.platform (n := n) (KemSK := KemSK) reserveRegistration) setup checks source.verify packet)
    (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.accept_frame _ _ setup checks source.verify packet)
    (({before.1 with parsedAccepts := before.1.parsedAccepts + 1}, before.2))
  have same := congrArg (simulateQ RegistrationNativePlatformPublicFrontend.embedLocal) framedServer
  simpa only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
    StateT.run, bind_apply, get_apply, pure_bind, modify_apply, simulateQ_map,
    project, publicProject] using same

omit primitive in
/-- Every ordinary send/receive callback reads only owner routing and its actual platform state, retaining all existing World effects. -/
theorem record_source (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.record (n := n) (KemSK := KemSK) reserve query).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.record reserve query).run (project before) := by
  rcases query with (send | raw) | ⟨index, plaintext | raw⟩
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, publicProject, map_bind, map_pure, Prod.map, id_eq, erase_idem]
  · rfl
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, publicProject]
    cases before.1.beacons[index]? <;> simp only [map_bind, map_pure, Prod.map, id_eq] <;>
      simp only [project, publicProject, erase_idem]
  · simp only [RegistrationNativePlatformPublicFrontend.record, StateT.run, project, publicProject]
    cases before.1.beacons[index]? <;> simp only [map_pure, Functor.map_map, Prod.map, id_eq] <;>
      simp only [project, publicProject, erase_idem]

def Nonmaterial : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.build _ _) | .inr (.finish _ _) => False
  | _ => True

/-- Every callback actually used by the masked frontend's nonmaterial branch has its closed literal source frame. -/
theorem nonmaterial_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (nonmaterial : Nonmaterial query)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (project before) := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
      StateT.run, lift_apply, simulateQ_map, Functor.map_map, Prod.map, id_eq, project, publicProject, erase_idem]
  · cases command with
    | build handle application | finish index packet => exact nonmaterial.elim
    | create edPin mlPin keyId =>
      exact create_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer edPin mlPin keyId before
    | bundle index =>
      exact bundle_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer index before
    | accept packet =>
      exact accept_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer packet before
    | hmac key bytes => simp only [RegistrationNativePlatformPublicFrontend.handler, StateT.run_pure, map_pure,
        Prod.map, id_eq, project_idem]
    | hash bytes => simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
        StateT.run, lift_apply, simulateQ_map, Functor.map_map, Prod.map, id_eq, project, publicProject, erase_idem]
    | serverSend keyId plaintext => exact record_source reserveFrame (.inl (.inl (plaintext,keyId))) before
    | serverRaw raw => exact record_source reserveFrame (.inl (.inr raw)) before
    | beaconSend index plaintext => exact record_source reserveFrame (.inr (index,.inl plaintext)) before
    | beaconRaw index raw => exact record_source reserveFrame (.inr (index,.inr raw)) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.server_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.create_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.bundle_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.accept_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.record_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source
