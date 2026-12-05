-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedPool
import BeaconcryptCore.Computational.RegistrationCredentialBridge
/-! The actual authentication result fixes the original packet's verified fields through the same controller and full reached-state support. Its final native mask changes no reply, and no World-state inversion or independent credential is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Any actual accepted H authentication retains the same packet's typed verified tuple under its exact fixed controller interpreter. -/
theorem authentication_packet_parsed (cells : QueryImpl CellSpec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : StateH n source P KemSK)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support (simulateQ cells
      ((authenticateH crypto verify pin packet).run before))) :
    RegistrationCredentialBridge.parsedPacket packet = some (PqxdhHeadlineBridges.typedVerified authenticated.registration) := by
  simp only [authenticateH, finishNativeH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply : actual.1 = .ok (events, .Accepted authenticated) := (congrArg Prod.fst returned).symm
  change actual ∈ support (simulateQ cells
    ((simulateQ (authenticationCallbacksH crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)).run before)) at member
  rw [QueryImpl.simulateQ_mapStateTBase_run] at member
  have same : actual = (.ok (events, .Accepted authenticated), actual.2) := Prod.ext reply rfl
  have exactMember := same ▸ member
  exact RegistrationCredentialBridge.interpreted_accepted_parsed
    (cells.mapStateTBase (authenticationCallbacksH crypto verify)) pin packet events authenticated before actual.2 exactMember

set_option backward.isDefEq.respectTransparency false in
/-- The same public identity and unsigned tuple parsers determine the original full parsed packet. -/
theorem packet_parsed_tuple (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
    RegistrationCredentialBridge.parsedPacket packet = some (identity, keys) := by
  have tuple : (do
      let pre ← PqxdhEd25519EufCma.parsePrekeyMessage ((absBytes packet.pre_key).drop 64)
      let one ← PqxdhEd25519EufCma.parseOneTimeMessage ((absBytes packet.one_time_key).drop 64)
      let pq ← PqxdhEd25519EufCma.parsePqMessage ((absBytes packet.pq_key).drop 64)
      pure (PqxdhEd25519EufCma.Phase1KeyTuple.mk pre one pq)) = some keys := by
    simp only [PqxdhDeploymentPublishedTuple.candidateTuple, RegistrationRootInput.candidate,
      PqxdhEd25519EufCma.splitAttachedSignature, absBytes, List.length_map, Std.Array.length_eq] at tupleRead
    exact tupleRead
  unfold RegistrationCredentialBridge.parsedPacket PqxdhHeadlineBridges.parsedBytes
  rw [identityRead]
  have paired := congrArg (fun answer => (fun value => (identity, value)) <$> answer) tuple
  simpa [map_bind] using paired

/-- The actual accepted registration has precisely the identity and tuple decoded from that same packet. -/
theorem authentication_tuple_fields (cells : QueryImpl CellSpec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : StateH n source P KemSK)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support (simulateQ cells
      ((authenticateH crypto verify pin packet).run before))) :
    PqxdhHeadlineBridges.typedVerified authenticated.registration = (identity, keys) :=
  Option.some.inj ((authentication_packet_parsed cells crypto verify pin packet events authenticated before after supported).symm.trans
    (packet_parsed_tuple packet identity keys identityRead tupleRead))

/-- The actual native verified KEM buffer requested by Server agreement is the same decoded public KEM key. -/
theorem authentication_pq_field (cells : QueryImpl CellSpec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : StateH n source P KemSK)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support (simulateQ cells
      ((authenticateH crypto verify pin packet).run before))) :
    RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = keys.pqKey :=
  congrArg (fun parsed => parsed.2.pqKey)
    (authentication_tuple_fields cells crypto verify pin packet identity keys identityRead tupleRead
      events authenticated before after supported)

/-- A native lens keeps the complete private provider while retaining its actual returned Native effects. -/
theorem native_provider_view {A : Type}
    (work : StateT (NativeH n source P) (OracleComp CellSpec) A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((nativeWorkH work).run before)) :
    providerView result.2 = providerView before := by
  simp only [nativeWorkH, StateT.run, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

/-- Every ordinary backend result retains the same full provider, including actual scalar generation and reached auxiliary effects. -/
theorem primitive_provider_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    providerView result.2 = providerView before := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

/-- All actual authentication callback branches internally frame the whole private provider while allowing their genuine World/cache effects. -/
theorem authentication_callback_provider_view (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH crypto verify query).run before)) :
    providerView result.2 = providerView before := by
  cases query with
  | hash request =>
    simp only [authenticationCallbacksH, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, member, finished⟩ := supported
    have prior := native_provider_view _ before actual member
    have same := OracleComp.eq_of_mem_support_pure _ finished
    exact (congrArg (fun point => providerView point.2) same).trans prior
  | mldsa request => exact congrArg (fun point => providerView point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | ed25519 request => exact congrArg (fun point => providerView point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The complete actual authentication keeps the full private provider for every Rust outcome and actual final mask. -/
theorem authentication_provider_view (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH crypto verify pin packet).run before)) :
    providerView result.2 = providerView before := by
  simp only [authenticateH, finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query (authenticationCallbacksH crypto verify)
    (fun state => providerView state = providerView before)
    (fun query state prior reached entered =>
      (authentication_callback_provider_view crypto verify query state reached entered).trans prior)
    (RegistrationAuthenticationExecutor.begin pin packet) before rfl actual member

/-- Every fixed cell interpretation preserves the complete actual authentication provider poststate. -/
theorem authentication_provider_view_simulated (cells : QueryImpl CellSpec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((authenticateH crypto verify pin packet).run before))) :
    providerView result.2 = providerView before :=
  authentication_provider_view crypto verify pin packet before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

/-- Actual observed Current authentication keeps the same private provider and all reached state associations. -/
theorem current_authentication_provider_view {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (currentRun cfg exposed index world stop
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before)) :
    providerView result.2.2 = providerView before.2 := by
  rw [current_authenticate_run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact authentication_provider_view_simulated _ cfg.setup.source.crypto source.verify pin packet before.2 actual member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_packet_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_packet_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.packet_parsed_tuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.packet_parsed_tuple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_tuple_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_tuple_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_pq_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_pq_field

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_provider_view_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_provider_view_simulated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authentication_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authentication_provider_view
