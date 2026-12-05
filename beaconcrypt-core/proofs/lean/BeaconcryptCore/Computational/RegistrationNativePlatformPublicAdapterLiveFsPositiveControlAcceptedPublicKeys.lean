-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAuthenticationPublicKeys
/-! SAME actual successful Accept and its source-verified public tuple. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
local notation "Current" => RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec

/-- A successful original after-pin result retains its SAME accepted authentication member and SAME reached-state continuation. -/
theorem current_after_pin_accepted {S : Type}
    (impl : QueryImpl Current (StateT S ProbComp))
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : S) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    ∃ actualPin events authenticated middle,
      pin = .ok (.Some actualPin) ∧
      (.ok (events, .Accepted authenticated), middle) ∈ support
        ((impl (.inr (.authenticate actualPin packet))).run before) ∧
      (.ok (some handle), after) ∈ support
        ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run middle) := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
  | ok pin =>
    cases pin with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
    | some actualPin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, member, tail⟩ := supported
      cases checked with
      | fail error => simp at tail
      | div => simp at tail
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated => exact ⟨actualPin, events, authenticated, middle, rfl, member, tail⟩
        all_goals simp at tail

/-- The original typed tick, pin, accepted authentication and tail retain their SAME supported intermediate states. -/
theorem current_typed_accepted {S : Type}
    (impl : QueryImpl Current (StateT S ProbComp)) (packet : registration.InitPacket)
    (before after : S) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    ∃ ticked actualPin pinned events authenticated middle,
      ((), ticked) ∈ support ((impl (.inr .tick)).run before) ∧
      (.ok (.Some actualPin), pinned) ∈ support ((impl (.inr .pin)).run ticked) ∧
      (.ok (events, .Accepted authenticated), middle) ∈ support
        ((impl (.inr (.authenticate actualPin packet))).run pinned) ∧
      (.ok (some handle), after) ∈ support
        ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run middle) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨tickReply, ticked⟩, tick, suffix⟩ := supported
  obtain ⟨⟨pin, pinned⟩, pinMember, afterPin⟩ := suffix
  obtain ⟨actualPin, events, authenticated, middle, pinEq, member, tail⟩ :=
    current_after_pin_accepted impl packet pin pinned after handle afterPin
  cases tickReply
  exact ⟨ticked, actualPin, pinned, events, authenticated, middle, tick, pinEq ▸ pinMember, member, tail⟩

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- A successful actual H Accept exposes the authentication member from that SAME run, retaining its actual before/after H states. -/
theorem accept_h_authentication_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (reserve : StateT P ProbComp Bool)
    (rootIndex : Nat) (packet : registration.InitPacket) (cells : QueryImpl CellSpec ProbComp)
    (before after : StateH n source P KemSK) (handle : Nat) (observations : List (Option CellService.Handle))
    (supported : ((.ok (some handle), observations), after) ∈ support (simulateQ cells
      ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve rootIndex packet).run before))) :
    ∃ (pin : session.ServerAuthenticationPin) (events : List RegistrationAuthenticationFlow.Event)
      (authenticated : registration.AuthenticatedInit) (authBefore authAfter : StateH n source P KemSK),
      (.ok (events, .Accepted authenticated), authAfter) ∈ support (simulateQ cells
        ((authenticateH setup.source.crypto source.verify pin packet).run authBefore)) := by
  simp only [acceptH, runObservedH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply : actual.1 = .ok (some handle) := (congrArg (fun point => point.1.1) returned).symm
  change actual ∈ support (simulateQ cells
    ((simulateQ (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run ([], before))) at member
  rw [QueryImpl.simulateQ_mapStateTBase_run] at member
  have same : actual = (.ok (some handle), actual.2) := Prod.ext reply rfl
  obtain ⟨ticked, pin, pinned, events, authenticated, middle, tickMember, pinMember, authMember, tail⟩ :=
    current_typed_accepted (cells.mapStateTBase
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve rootIndex))
      packet ([], before) actual.2 handle (same ▸ member)
  change (.ok (events, .Accepted authenticated), middle) ∈ support (simulateQ cells
    ((liftObservedH (authenticateH setup.source.crypto source.verify pin packet)).run pinned)) at authMember
  simp only [liftObservedH, StateT.run, simulateQ_map] at authMember
  obtain ⟨checked, checkedMember, checkedEq⟩ := OracleComp.mem_support_map_peel _ _ authMember
  have exactReply : checked.1 = .ok (events, .Accepted authenticated) := (congrArg Prod.fst checkedEq).symm
  have checkedSame : checked = (.ok (events, .Accepted authenticated), checked.2) := Prod.ext exactReply rfl
  exact ⟨pin, events, authenticated, pinned.2, checked.2, checkedSame ▸ checkedMember⟩

/-- The SAME successful actual Accept verifies the literal packet's public tuple under the actual original coins. -/
theorem accept_h_public_keys {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (reserve : StateT P ProbComp Bool)
    (rootIndex : Nat) (packet : registration.InitPacket) (service : QueryImpl CellService.Spec ProbComp)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before after : StateH n source P KemSK) (handle : Nat) (observations : List (Option CellService.Handle))
    (supported : ((.ok (some handle), observations), after) ∈ support (simulateQ (service + CellService.coins)
      ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve rootIndex packet).run before))) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) = some (identity, keys) := by
  obtain ⟨pin, events, authenticated, authBefore, authAfter, member⟩ := accept_h_authentication_supported
    setup checks representation seed selected pairs publicKey challenge exposed reserve rootIndex packet
    (service + CellService.coins) before after handle observations supported
  let writer : RawCtxMixedShared.Writer := fun _ => none
  let kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec (StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp) :=
    fun _ => pure ⟨RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 76#usize (List.Vector.replicate 76 0)⟩
  have verified := authenticate_accepted_keys service setup.source.crypto source.verify writer kdf pin packet
    authBefore authAfter events authenticated member
  have tuple := authentication_tuple_fields (service + CellService.coins) setup.source.crypto source.verify pin packet
    identity keys identityRead tupleRead events authenticated authBefore authAfter member
  change PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
    some (PqxdhHeadlineBridges.typedVerified authenticated.registration) at verified
  exact verified.trans (congrArg some tuple)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_pin_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_pin_accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_typed_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_typed_accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_authentication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_authentication_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_public_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_public_keys
