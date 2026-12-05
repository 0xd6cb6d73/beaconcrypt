-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource
/-! Every actual current typed callback respects forgetting earlier stored completed applications. This operational quotient retains all callback replies and source failures, complete native environment and persistent platform state; it is a component of the ideal public-view proof rather than a confidentiality assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
variable {P E A I KemSK : Type} {base : OracleSpec I} {n : Nat}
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

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual nonmaterial embedding retains an established original frontend quotient while forwarding the same complete lower query tree and private stop bit. -/
theorem other_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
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
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (initialProject before) := by
  have lowered := congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower) framed
  have transported := congrArg (Functor.map (fun result => (result.1, (result.2, before.2)))) lowered
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run, simulateQ_map,
    Functor.map_map, Prod.map, id_eq, initialProject] using transported

omit primitive in
private theorem owner_idem (before : RegistrationNativePublicOwners.Owner source) : owner (owner before) = owner before := by
  simp only [owner, selected, phase_idem]

variable (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- Every literal current callback preserves the complete application quotient, including actual selected material stages and all later ordinary record routes. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before =
      Prod.map id initialProject <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run (initialProject before) := by
  rcases query with coin | command
  · apply other_source
    simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
      StateT.run, lift_apply, simulateQ_map, Functor.map_map, Prod.map, id_eq,
      project, frontend, List.map_map, Function.comp_def, owner_idem]
  · cases command with
    | build handle application =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.build_source setup sign view failure allocation erased
        helper writer reservePeer selectedSlot knownKeys placeholder handle application before
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.finish_source setup wire selectedSlot knownKeys index packet before
    | create edPin mlPin keyId =>
      apply other_source
      exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.create_source setup selectedOwner publicPrekey edPin mlPin keyId before.1
    | bundle index =>
      apply other_source
      exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.bundle_source writer setup selectedOwner publicPrekey index before.1
    | accept packet =>
      apply other_source
      simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
        StateT.run, bind_apply, get_apply, pure_bind, modify_apply,
        RegistrationNativePlatformPublicFrontend.serverOpen, simulateQ_map,
        Functor.map_map, Prod.map, id_eq, project, frontend, List.map_map, Function.comp_def, owner_idem]
    | hmac key bytes =>
      apply other_source
      simp only [RegistrationNativePlatformPublicFrontend.handler, StateT.run_pure, map_pure, Prod.map, id_eq, project_idem]
    | hash bytes =>
      apply other_source
      simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
        StateT.run, lift_apply, simulateQ_map, Functor.map_map, Prod.map, id_eq,
        project, frontend, List.map_map, Function.comp_def, owner_idem]
    | serverSend keyId plaintext =>
      apply other_source
      exact record_source reserveFrame (.inl (.inl (plaintext, keyId))) before.1
    | serverRaw bytes =>
      apply other_source
      exact record_source reserveFrame (.inl (.inr bytes)) before.1
    | beaconSend index plaintext =>
      apply other_source
      exact record_source reserveFrame (.inr (index, .inl plaintext)) before.1
    | beaconRaw index bytes =>
      apply other_source
      exact record_source reserveFrame (.inr (index, .inr bytes)) before.1

noncomputable def quotient : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
      (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))) :=
  fun query before => Prod.map id initialProject <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before

/-- The entire adaptive literal frontend factors through the application quotient, with all actual callback replies and failures retained in the original lower query tree. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id initialProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire source sign
        selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        selectedSlot knownKeys placeholder) work).run before =
      (simulateQ (quotient setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run (initialProject before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ initialProject
    (query_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.other_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.other_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.program_source
