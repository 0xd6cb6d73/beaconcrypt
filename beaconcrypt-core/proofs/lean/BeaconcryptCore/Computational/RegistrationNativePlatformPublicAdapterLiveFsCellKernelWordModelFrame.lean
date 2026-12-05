-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAcceptCounter
/-! Exact native session-roster framing before actual Server retention. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

omit primitives in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The literal pin callback can change its World/platform state, but not its Server session roster. -/
theorem pin_sessions (before : Native (n := n) (source := source) (P := P))
    (result : RustM (core.option.Option session.ServerAuthenticationPin) × Native (n := n) (source := source) (P := P))
    (called : result ∈ support ((nativeAmbient (.inr .pin)).run before)) : result.2.1.server.sessions = before.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformSourceBuild.pin, RegistrationNativePlatformPackedState.pack,
    StateT.run, map_apply, Functor.map_map] at called
  obtain ⟨actual, _, same⟩ := mem_support_map_peel _ _ called
  exact congrArg (fun result : _ × Native (n := n) (source := source) (P := P) => result.2.1.server.sessions) same

attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit primitives in
/-- Authentication updates only the actual shared World coordinate. -/
theorem authenticate_local (coins : QueryImpl unifSpec (StateT P ProbComp)) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : RegistrationServerFrontendCompiler.State n) (platform : P)
    (result : (RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × RegistrationServerFrontendCompiler.State n) × P)
    (called : result ∈ support (((RegistrationNativePlatformSourceAccept.authenticate coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet).run before).run platform)) :
    result.1.2.sessions = before.sessions := by
  simp only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run, map_apply, support_map, Set.mem_image] at called
  obtain ⟨actual, _, same⟩ := called
  cases same
  rfl

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate

/-- The literal Init authentication callback preserves the Server session roster on every result. -/
theorem authenticate_sessions (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : Native (n := n) (source := source) (P := P))
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × Native (n := n) (source := source) (P := P))
    (called : result ∈ support ((nativeAmbient (.inr (.authenticate pin packet))).run before)) : result.2.1.server.sessions = before.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, Functor.map_map] at called
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have frame := authenticate_local setup wire route RegistrationNativePlatformMldsaProgram.coins pin packet before.1.server before.2 actual reached
  exact (congrArg (fun result : _ × Native (n := n) (source := source) (P := P) => result.2.1.server.sessions) same).trans frame


/-- Agreement primitives update only the actual role/backend and preserve the Server roster. -/
theorem primitive_sessions (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : Native (n := n) (source := source) (P := P))
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × Native (n := n) (source := source) (P := P))
    (called : result ∈ support ((nativeAmbient (.inl (.primitive query))).run before)) : result.2.1.server.sessions = before.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, RegistrationNativeKemServerInterface.withRole,
    StateT.run, Functor.map_map, support_map, Set.mem_image] at called
  obtain ⟨actual, _, same⟩ := called
  cases same
  rfl

/-- Reservation may change platform state but cannot change the Server roster. -/
theorem reserve_sessions (before : Native (n := n) (source := source) (P := P))
    (result : Bool × Native (n := n) (source := source) (P := P))
    (called : result ∈ support ((nativeAmbient (.inr .reserve)).run before)) : result.2.1.server.sessions = before.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, StateT.lift, StateT.run, bind_pure_comp, map_apply, Functor.map_map,
    support_map, Set.mem_image] at called
  obtain ⟨actual, _, same⟩ := called
  cases same
  rfl

#guard_full_output_values authenticate_sessions includes [authenticate_local]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService includes [RegistrationNativePlatformSourceAccept.authenticate, RegistrationNativePlatformSourceBuild.pin]
#guard_full_output_values RegistrationNativeKemServerInterface.other includes [RegistrationNativeKemBackend.serverOther]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.pin_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.pin_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.reserve_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.reserve_sessions
