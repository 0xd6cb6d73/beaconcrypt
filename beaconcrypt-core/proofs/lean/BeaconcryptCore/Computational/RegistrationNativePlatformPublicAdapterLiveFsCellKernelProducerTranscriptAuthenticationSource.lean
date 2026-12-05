-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource
/-! The actual live root-model authentication callback supplies its same literal packet and complete public accepted key tuple before later root/getter/retention operations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same actual model-service authentication callback verifies exactly the public accepted tuple of its literal packet, independently of subsequent root replies or retention. -/
theorem authenticated (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : ModelState) (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (called : (.ok (events, .Accepted authenticated), after) ∈ support
      ((modelService (.inl (.inr (.authenticate pin packet)))).run before)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, StateT.run, Functor.map_map, support_map] at called
  obtain ⟨actual, reached, same⟩ := called
  have reply : actual.1.1 = .ok (events, .Accepted authenticated) := congrArg Prod.fst same
  simp only [map_apply, support_map] at reached
  obtain ⟨physical, supported, projected⟩ := reached
  have physicalReply : physical.1.1 = .ok (events, .Accepted authenticated) :=
    (congrArg (fun result => result.1.1) projected).trans reply
  change ((physical.1.1, physical.1.2), physical.2) ∈ _ at supported
  rw [physicalReply] at supported
  exact RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource.accepted setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    RegistrationNativePlatformPublicAdapterRouting.route source.verify pin packet before.1.1.1.server physical.1.2 before.1.1.2 physical.2 events authenticated supported

#guard_full_output_values authenticated includes [RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource.accepted]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service includes [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther includes [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService includes [RegistrationNativePlatformSourceAccept.authenticate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource.authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource.authenticated
