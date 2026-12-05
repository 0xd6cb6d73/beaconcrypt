-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCurrentReplay
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAuthLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence
/-! Actual authentication retains the full current frontend and accepts the same parsed packet under its actual full pin. Same-state cell interpretation, the existing exact production projection and original source support laws supply success without a source or whole-method premise. Current then performs its own pin, authentication, both replay views, reservation, bounded driver and reached-state retention. Parser and empty-store facts remain local same-prefix obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Every actual authentication callback retains the current full pin, control, consumed IDs and session roster. -/
theorem authentication_callback_image (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH crypto verify query).run before)) :
    frontendImage result.2 = frontendImage before := by
  cases query with
  | hash request =>
    simp only [authenticationCallbacksH, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, member, finished⟩ := supported
    have priorImage := world_image _ before actual member
    have same := OracleComp.eq_of_mem_support_pure _ finished
    exact (congrArg (fun point => frontendImage point.2) same).trans priorImage
  | mldsa request => exact congrArg (fun point => frontendImage point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | ed25519 request => exact congrArg (fun point => frontendImage point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The complete actual authentication and original final mask preserve full frontend ownership internally. -/
theorem authentication_image (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH crypto verify pin packet).run before)) :
    frontendImage result.2 = frontendImage before :=
  finish_native_image _ before result
    (fun actual member => simulate_image (authenticationCallbacksH crypto verify)
      (fun query state after reached => authentication_callback_image crypto verify query state after reached)
      (RegistrationAuthenticationExecutor.begin pin packet) before actual member) supported

private theorem map_member {A B : Type} (f : A → B) (work : ProbComp A) (value : A)
    (member : value ∈ support work) : f value ∈ support (f <$> work) := by
  rw [support_map]
  exact ⟨value, member, rfl⟩

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program

/-- Every supported actual configured authentication accepts its same parsed tuple and retains the exact full pin and current frontend. -/
theorem control_authentication_success
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : StateH n control Unit Unit)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((authenticateH cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet).run before)) →
    ∃ events authenticated, result.1 = .ok (events, .Accepted authenticated) ∧
      authenticated.binding.server_pin = pin ∧ frontendImage result.2 = frontendImage before := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  let work := (authenticateH cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet).run before
  have same := onlyCoins_interpret work (authenticate_only cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet before)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop) (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source controlTag) (fun _ => 0)) RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  have production := (congrArg (fun w => result ∈ support w) same).mp supported
  have mapped := map_member (Prod.map id (projW cfg.setup.source controlTag)) _ result production
  have rendered := RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_masked_render cfg controlTag pin packet before
  have sourceMember := (congrArg (fun w => Prod.map id (projW cfg.setup.source controlTag) result ∈ support w) rendered).mp mapped
  obtain ⟨bytePoint, byteMember, byteEq⟩ := OracleComp.mem_support_map_peel _ _ sourceMember
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorldWork, StateT.run] at byteMember
  obtain ⟨worldPoint, worldMember, worldEq⟩ := OracleComp.mem_support_map_peel _ _ byteMember
  obtain ⟨events, authenticated, reply⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthSource.world controlTag controlHmac
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.route
      pin packet identity keys identityRead tupleRead _ worldPoint worldMember
  have worldPair : worldPoint = (.ok (events, .Accepted authenticated), worldPoint.2) := Prod.ext reply rfl
  have exactMember := worldPair ▸ worldMember
  have pinBound := RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.world cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.route
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet _ worldPoint.2 events authenticated exactMember
  have replySame : result.1 = worldPoint.1 :=
    (congrArg Prod.fst byteEq).trans (congrArg Prod.fst worldEq)
  exact ⟨events, authenticated, replySame.trans reply, pinBound,
    authentication_image cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet before result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)⟩

/-- The actual Current authentication query keeps the incoming observations around the same complete authentication poststate. -/
theorem current_authenticate_run {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before.2) := by
  simp only [currentRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, acceptHandlerH, serverSideH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, simulateQ_map]

/-- Actual Current authentication has a supported accepted result with its exact full pin and actual preserved frontend. -/
theorem control_current_authentication_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    ∃ events authenticated after,
      (.ok (events, .Accepted authenticated), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before) ∧
      authenticated.binding.server_pin = pin ∧ frontendImage after.2 = frontendImage before.2 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((authenticateH cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet).run before.2))
  obtain ⟨events, authenticated, reply, pinBound, image⟩ := control_authentication_success initial prepared world stop
    pin packet identity keys identityRead tupleRead before.2 actual member
  refine ⟨events, authenticated, (before.1, actual.2), ?_, pinBound, image⟩
  rw [current_authenticate_run, support_map]
  exact ⟨actual, member, Prod.ext reply rfl⟩

/-- Actual afterPin authenticates the same packet under its current complete pin and derives all later replay/reservation/driver/retention success internally. -/
theorem control_after_pin_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet (.ok (.Some before.2.1.1.server.pin))) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨events, authenticated, middle, member, pinBound, frame⟩ := control_current_authentication_supported initial prepared
    exposed index world stop before.2.1.1.server.pin packet identity keys identityRead tupleRead before
  have consumed := congrArg (fun image => image.consumed) frame
  have roster := congrArg (fun image => image.sessions) frame
  change middle.2.1.1.server.sessions = before.2.1.1.server.sessions at roster
  have pin := congrArg (fun image => image.pin) frame
  have current := congrArg (fun image => image.control) frame
  obtain ⟨ready, after, tail, appended, bound, finalPin, finalControl⟩ := control_after_authentication_supported initial prepared
    exposed index world stop authenticated middle (consumed.trans empty)
  refine ⟨ready, after, ?_, appended.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    (congrArg (fun binding => binding.server_pin) bound).trans pinBound,
    finalPin.trans pin, finalControl.trans current⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, current_bind_run, mem_support_bind_iff]
  refine ⟨(.ok (events, .Accepted authenticated), middle), member, ?_⟩
  simpa only [roster] using tail

/-- Actual Current Accept obtains its own full pin before authenticating the same packet and deriving original replay-aware allocation. -/
theorem control_current_accept_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_after_pin_supported initial prepared exposed index world stop
    packet identity keys identityRead tupleRead (observedMask before) empty
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, current_bind_run, current_pin_run, pure_bind]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_authentication_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_authentication_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authenticate_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authenticate_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_supported
