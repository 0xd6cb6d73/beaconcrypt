-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial
/-! The actual masked frontend retains the same callback tree after projecting only its fine record-request journal. Local source lemmas discharge the concrete callbacks; this module supplies the stop-state wrapper and the adaptive handler fold. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend (project publicProject initialProject)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem other_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (framed : Prod.map id project <$>
      (RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1 =
      Prod.map id project <$>
      (RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (project before.1)) :
    Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (initialProject before) := by
  have lower := congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower) framed
  have kept := congrArg (Functor.map (fun result => (result.1,(result.2,before.2)))) lower
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run, simulateQ_map,
    Functor.map_map, initialProject, project, publicProject, Prod.map, id_eq] using kept

variable (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- Every literal masked callback has the exact fine-journal quotient, derived from its actual source body. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before =
      Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run (initialProject before) := by
  cases query with
  | inl coin =>
    apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) before
    exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) trivial before.1
  | inr command => cases command with
    | build handle application =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_build_source setup sign view failure allocation erased helper writer reservePeer
        selectedSlot knownKeys placeholder handle application before
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.masked_finish_source setup wire selectedSlot knownKeys index packet before
    | create edPin mlPin keyId =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.create edPin mlPin keyId)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.create edPin mlPin keyId)) trivial before.1

    | bundle owner =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.bundle owner)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.bundle owner)) trivial before.1

    | accept packet =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet)) trivial before.1

    | hmac key message =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.hmac key message)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.hmac key message)) trivial before.1

    | hash bytes =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.hash bytes)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.hash bytes)) trivial before.1

    | serverSend key plaintext =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.serverSend key plaintext)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.serverSend key plaintext)) trivial before.1

    | serverRaw raw =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.serverRaw raw)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.serverRaw raw)) trivial before.1

    | beaconSend owner plaintext =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.beaconSend owner plaintext)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.beaconSend owner plaintext)) trivial before.1

    | beaconRaw owner raw =>
      apply other_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.beaconRaw owner raw)) before
      exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source setup checks wire sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.beaconRaw owner raw)) trivial before.1

/-- The whole adaptive masked frontend factors through this journal quotient, retaining every original oracle query and all other local poststate fields. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run before =
      Prod.map id initialProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run (initialProject before) := by
  let original := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
  let projected : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
        (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))) := fun query state =>
    Prod.map id initialProject <$> (original query).run state
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq original projected initialProject
    (fun query state => query_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query state) work before
  have started := OracleComp.map_run_simulateQ_eq_of_query_map_eq original projected initialProject
    (fun query state => query_source setup checks wire sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query state) work (initialProject before)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.initial_idem] at started
  exact same.trans started.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.program_source
