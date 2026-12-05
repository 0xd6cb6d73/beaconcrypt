-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptFacts
/-! The actual authentication result retains original source verification at the same receipt context. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationAuthenticationShared.begin

/-- Actual accepted World authentication yields original public-key verification for that SAME authenticated packet. -/
theorem world_authentication_verified (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (before after : PqxdhRecordLiftWorld.State n)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (called : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationWorldAuthentication.begin (n := n) setup codec route verify pin packet).run before)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  have shared := RegistrationWorldAuthentication.begin_native_support (n := n) setup codec route verify pin packet
    before after events authenticated called
  have accepted := RegistrationRootInput.accepted_source setup.source.crypto verify codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl setup.source) pin packet (RegistrationWorldAuthentication.project (n := n) before)
    (RegistrationWorldAuthentication.project (n := n) after) events authenticated shared
  exact accepted


private theorem original_coins_run {P Value : Type} (work : ProbComp Value) (before : P) :
    ((simulateQ (RegistrationNativePlatformMldsaProgram.coins (Platform := P)) work).run before) =
      (fun value => (value, before)) <$> work := by
  change ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT P ProbComp)) work).run before) = _
  rw [simulateQ_liftTarget, simulateQ_ofLift_eq_self]
  simp only [liftM_run_StateT, bind_pure_comp]

/-- The actual source authentication callback retains original verification through BOTH state layers. -/
theorem source_authentication_verified {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (before after : RegistrationServerFrontendCompiler.State n)
    (previous reached : P) (events : List RegistrationAuthenticationFlow.Event)
    (authenticated : registration.AuthenticatedInit)
    (called : ((.ok (events, .Accepted authenticated), after), reached) ∈ support
      (((RegistrationNativePlatformSourceAccept.authenticate
        (RegistrationNativePlatformMldsaProgram.coins (Platform := P)) setup codec route verify pin packet).run before).run previous)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  rw [RegistrationNativePlatformSourceAccept.authenticate_run, StateT.run_map, original_coins_run] at called
  simp only [Functor.map_map] at called
  obtain ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
  rcases actual with ⟨answer, world⟩
  have reply : answer = .ok (events, .Accepted authenticated) := congrArg (fun value => value.1.1) same.symm
  subst answer
  exact world_authentication_verified setup codec route verify pin packet before.world.world.1 world events authenticated supported


variable {E : Type} {source : RegistrationNativeMldsa.Source}
variable {P R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "ModelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
  (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
  selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate

/-- The actual symbolic model authentication leaf retains the SAME source-verified authenticated packet. -/
theorem model_authentication_verified (exposed : Bool) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (before after : ModelState)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (called : (.ok (events, .Accepted authenticated), after) ∈ support
      ((ModelService exposed (.inl (.inr (.authenticate pin packet)))).run before)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, Functor.map_map] at called
  obtain ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
  have outerReply : actual.1.1 = .ok (events, .Accepted authenticated) := congrArg Prod.fst same.symm
  change actual ∈ support (((fun result =>
      (result.1, RegistrationNativeKemServerState.mask {before.1.1.1 with server := result.2})) <$>
      (RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformMldsaProgram.coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        RegistrationNativePlatformPublicAdapterRouting.route source.verify pin packet).run before.1.1.1.server).run before.1.1.2) at supported
  rw [StateT.run_map] at supported
  obtain ⟨leaf, leafSupported, leafSame⟩ := mem_support_map_peel _ _ supported
  have reply : leaf.1.1 = .ok (events, .Accepted authenticated) :=
    (congrArg (fun value => value.1.1) leafSame.symm).trans outerReply
  rcases leaf with ⟨⟨answer, server⟩, platformAfter⟩
  change answer = .ok (events, .Accepted authenticated) at reply
  subst answer
  exact source_authentication_verified setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    RegistrationNativePlatformPublicAdapterRouting.route source.verify pin packet before.1.1.1.server server
    before.1.1.2 platformAfter events authenticated leafSupported


#guard_full_output_values world_authentication_verified includes [RegistrationWorldAuthentication.begin_native_support, RegistrationRootInput.accepted_source]
#guard_full_output_values source_authentication_verified includes [world_authentication_verified, original_coins_run]
#guard_full_output_values model_authentication_verified includes [source_authentication_verified]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.world_authentication_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.world_authentication_verified
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.source_authentication_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.source_authentication_verified
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.model_authentication_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.model_authentication_verified
