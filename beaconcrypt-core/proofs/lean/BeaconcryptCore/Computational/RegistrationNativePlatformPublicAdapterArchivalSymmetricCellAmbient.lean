-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
/-! The actual pool-free Current service routes both native initial build and both ongoing record directions to ONE common full76 cell service. All other source callbacks, dynamic allocators/writers, native state and original uniform-mask discipline are retained literally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemServerState (State mask)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Current Ambient)
open PqxdhJointKdf PqxdhJointKdfGame
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]
local notation "Client" => State n source

def server (work : StateT (RegistrationServerFrontendCompiler.State n) m Value) : StateT Client m Value :=
  fun before => (fun result => (result.1, mask { before with server := result.2 })) <$> work.run before.server

def world (work : StateT (PqxdhRecordLiftWorld.State n) m Value) : StateT Client m Value :=
  fun before => (fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before result.2)) <$>
    work.run before.server.world.world.1

noncomputable def record (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserveFrame : Nat → m (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) :
    StateT Client m ((PqxdhRecordLiftInterface.RecordSpec .O).Range query) :=
  match query with
  | .inl query => world (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded coins cells setup
      (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inl query))))
  | .inr (owner, .inl plaintext) => fun before => match before.beacons[owner]? with
      | none => pure (none, before)
      | some selected => (world (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded coins cells setup
          (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
          (.inr (.inr (.inr (selected.worldOwner, .inl plaintext)))))).run before
  | .inr (owner, .inr raw) => fun before => match before.beacons[owner]? with
      | none => pure (.None, before)
      | some selected => (world (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded coins cells setup
          (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
          (.inr (.inr (.inr (selected.worldOwner, .inr raw)))))).run before

variable [primitive : AdapterSealPrimitive.Operations]
variable (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m)
    (reserveRegistration reservePeer : m Bool)
    (reserveFrame : Nat → m (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)

noncomputable def localService : QueryImpl (Current E) (StateT Client m)
  | .pin => server (RegistrationNativePlatformSourceBuild.pin coins)
  | .authenticate pin packet => server (RegistrationNativePlatformSourceAccept.authenticate coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet)
  | .reserve => StateT.lift reserveRegistration
  | .retain accepted => server (RegistrationNativePlatformServerSdk.liftNative coins (RegistrationServerNativeSource.retain created accepted))
  | .build handle application => server (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build coins cells setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
      (RegistrationNativeMldsa.owned source credential) helper writer handle application)
  | .record query => fun before => Prod.map id mask <$> (record coins cells setup wire reserveFrame route query).run before
  | .writer query => StateT.lift (writer query)

noncomputable def ambientService : QueryImpl (Ambient n source E) (StateT Client m)
  | .inl query => fun before => simulateQ coins
      ((RegistrationNativeKemServerInterface.other setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
        representation created query).run before)
  | .inr query => localService coins cells setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query

omit primitive in
/-- Both ongoing directions keep the actual native indexed Beacon lookup, dynamic writer/reservation and complete original source World when the shared cells are production cells. -/
theorem record_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) :
    record (n := n) (source := source) RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup wire reserveFrame route query =
      RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route query := by
  unfold record RegistrationNativePlatformOrdinaryKemHandler.record
  simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_source]
  rfl

/-- Every actual Current callback uses the same canonical source cells for initial and ongoing work, retaining the complete original native/platform state and all Rust refusal paths. -/
theorem local_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    localService (n := n) RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer =
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer := by
  funext query
  cases query <;> simp only [localService, RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.native_build_source, record_source]
  all_goals rfl

/-- The complete original pool-free KEM/root ambient service is recovered jointly from the shared initial/ongoing cell service, without a supplied source-body equality or an independent table. -/
theorem ambient_source (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (query : (Ambient n source E).Domain) :
    RegistrationNativePlatformPackedState.pack (ambientService RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query) =
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query := by
  cases query with
  | inl query =>
    funext before
    simp only [ambientService, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativePlatformPackedState.pack, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
    rfl
  | inr query =>
    simp only [ambientService, local_source, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService]

section Interpret
open RegistrationNativePlatformInterpret (state)
variable {J : Type} {spec : OracleSpec J}

omit primitive in
private theorem server_interpret (implementation : QueryImpl spec m)
    (work : StateT (RegistrationServerFrontendCompiler.State n) (OracleComp spec) Value) :
    state implementation (server (source := source) work) = server (state implementation work) := by
  funext before
  simp only [state, server, StateT.run, simulateQ_map]

omit primitive in
private theorem world_interpret (implementation : QueryImpl spec m)
    (work : StateT (PqxdhRecordLiftWorld.State n) (OracleComp spec) Value) :
    state implementation (world (source := source) work) = world (state implementation work) := by
  funext before
  simp only [state, world, StateT.run, simulateQ_map]

omit primitive in
/-- Native source owner selection and both ongoing directions commute with interpretation of the SAME initial/ongoing cell service and actual dynamic reservation. -/
theorem record_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserveFrame : Nat → OracleComp spec (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) :
    state implementation (record (n := n) (source := source) coins cells setup wire reserveFrame route query) =
      record (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query))
        setup wire (fun size => simulateQ implementation (reserveFrame size)) route query := by
  cases query with
  | inl query =>
    unfold record
    rw [world_interpret, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_interpret]
  | inr query =>
    rcases query with ⟨owner, request⟩
    funext before
    cases found : before.beacons[owner]? with
    | none => cases request <;> simp only [state, record, StateT.run, found, simulateQ_pure]
    | some selected =>
      cases request with
      | inl plaintext =>
        have law := world_interpret (n := n) (source := source) implementation
          (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded coins cells setup
            (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inr (selected.worldOwner, .inl plaintext)))))
        rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_interpret] at law
        simpa only [state, record, StateT.run, found] using congrFun law before
      | inr raw =>
        have law := world_interpret (n := n) (source := source) implementation
          (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded coins cells setup
            (RegistrationNativeWire.ledgerCodec wire) reserveFrame route (.inr (.inr (.inr (selected.worldOwner, .inr raw)))))
        rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_interpret] at law
        simpa only [state, record, StateT.run, found] using congrFun law before

omit primitive in
private theorem lift_interpret {S A : Type} (implementation : QueryImpl spec m) (work : OracleComp spec A) :
    state implementation (StateT.lift work : StateT S (OracleComp spec) A) = StateT.lift (simulateQ implementation work) := by
  funext before
  change simulateQ implementation ((StateT.lift work : StateT S (OracleComp spec) A).run before) =
    (StateT.lift (simulateQ implementation work) : StateT S m A).run before
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure]

omit primitive in
private theorem hash_interpret {Reader Response : Type} (implementation : QueryImpl spec m) (coins : QueryImpl unifSpec (OracleComp spec))
    (setup : Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased transcript : commitment.CommitmentTranscript) :
    state implementation (RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State) coins setup codec erased transcript) =
      RegistrationNativePlatformSourceSeal.hash (fun query => simulateQ implementation (coins query)) setup codec erased transcript := by
  unfold RegistrationNativePlatformSourceSeal.hash
  rw [RegistrationNativePlatformInterpret.state_bind]
  simp only [RegistrationNativePlatformServerCompletion.records, RegistrationNativePlatformBuildInterpret.local_native]
  apply bind_congr
  intro reply
  exact RegistrationNativePlatformInterpret.state_pure implementation _

private theorem build_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (OracleComp spec))
    (erased : commitment.CommitmentTranscript) (reservePeer : OracleComp spec Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (OracleComp spec))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (OracleComp spec))
    (handle : Nat) (application : Option (Slice U8)) :
    state implementation (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build (n := n)
      coins cells setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      view failure allocation erased reservePeer sign helper writer handle application) =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build
        (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure
        (fun before capacity => simulateQ implementation (allocation before capacity)) erased
        (simulateQ implementation reservePeer) sign (fun query => simulateQ implementation (helper query))
        (fun query => simulateQ implementation (writer query)) handle application := by
  unfold RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build
  rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.buildSource_interpret]
  simp only [hash_interpret]
  congr 1
  funext request
  exact RegistrationNativePlatformSourceSeal.sealing_interpret implementation coins setup _ view failure allocation request

omit primitive in
private theorem native_interpret (implementation : QueryImpl spec m) (coins : QueryImpl unifSpec (OracleComp spec))
    (work : StateT (RegistrationServerFrontendCompiler.State n) ProbComp Value) :
    state implementation (RegistrationNativePlatformServerSdk.liftNative coins work) =
      RegistrationNativePlatformServerSdk.liftNative (fun query => simulateQ implementation (coins query)) work := by
  funext before
  simp only [state, RegistrationNativePlatformServerSdk.liftNative, StateT.run, ← QueryImpl.simulateQ_compose]
  rfl

/-- The entire Current service commutes with one interpreter for initial and ongoing cells, retaining actual authentication, one-use retention, build, record and writer continuations. -/
theorem local_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (OracleComp spec))
    (reserveRegistration reservePeer : OracleComp spec Bool)
    (reserveFrame : Nat → OracleComp spec (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (OracleComp spec))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (OracleComp spec)) (query : (Current E).Domain) :
    state implementation (localService (n := n) coins cells setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query) =
      localService (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query))
        setup wire route created credential view failure (fun before capacity => simulateQ implementation (allocation before capacity))
        (simulateQ implementation reserveRegistration) (simulateQ implementation reservePeer)
        (fun size => simulateQ implementation (reserveFrame size)) erased
        (fun query => simulateQ implementation (helper query)) (fun query => simulateQ implementation (writer query)) query := by
  cases query with
  | pin => simp only [localService, server_interpret, RegistrationNativePlatformSourceBuild.pin_interpret]
  | authenticate pin packet => simp only [localService, server_interpret, RegistrationNativePlatformSourceAccept.authenticate_interpret]
  | reserve => simp only [localService, lift_interpret]
  | retain accepted => simp only [localService, server_interpret, native_interpret]
  | build handle application => simp only [localService, server_interpret, build_interpret]
  | record query =>
    funext before
    simp only [state, localService, StateT.run, simulateQ_map]
    congr 1
    exact congrFun (record_interpret implementation coins cells setup wire reserveFrame route query) before
  | writer query => simp only [localService, lift_interpret]

/-- Complete native ambient callbacks commute with the common cell interpreter; full get/put state, prior histories, authentication and every initial/ongoing callback remain joint. -/
theorem ambient_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (OracleComp spec))
    (reserveRegistration reservePeer : OracleComp spec Bool)
    (reserveFrame : Nat → OracleComp spec (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (OracleComp spec))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (OracleComp spec)) (query : (Ambient n source E).Domain) :
    state implementation (ambientService coins cells setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query) =
      ambientService (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query))
        setup checks wire route representation created credential view failure (fun before capacity => simulateQ implementation (allocation before capacity))
        (simulateQ implementation reserveRegistration) (simulateQ implementation reservePeer)
        (fun size => simulateQ implementation (reserveFrame size)) erased
        (fun query => simulateQ implementation (helper query)) (fun query => simulateQ implementation (writer query)) query := by
  cases query with
  | inl query =>
    funext before
    simp only [state, ambientService, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  | inr query =>
    exact local_interpret implementation coins cells setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query

end Interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.local_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.local_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.record_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.record_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.local_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.local_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_interpret

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient
