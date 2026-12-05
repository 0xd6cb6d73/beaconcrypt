-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds
/-! The actual archival prefix reductions retain full KEM preparation and their real/random challenger sampling and family operand/output bills, derived from original source resource inputs and original public/post budgets. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhKemIndCca
open RegistrationNativePlatformPublicExternalCaps (Caps)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
    (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
/-- Operational native prefix coins combine the exact source-derived callback envelope, original public low-query count and original real-post uniform bill. -/
def PrefixNativeCoins (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (postCaps : Fin 3 → Nat) : Nat :=
  PrefixCallbackFee qSign caps qKeygen qEncap * PrefixLowCount bounds budget +
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformBill false postCaps
/-- The full Extract adversary includes all C+1 key generations and its genuine encapsulation before the actual native prefix. -/
def PrefixExtractCoins (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (postCaps : Fin 3 → Nat) : Nat :=
  qKeygen + qKeygen * budget.create + qEncap + PrefixNativeCoins qSign caps qKeygen qEncap bounds budget postCaps
/-- Four actual prefix-reduction resource bills retain the hidden candidate, random family responses and exact family operand/output widths. -/
def PrefixFamilyResources (hmac : PqxdhSecretInputKdf.HmacSha512)
    (client : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool) (qCoins cap : Nat) : Prop :=
  (PqxdhCorrelatedExtractFamily.realGame hmac client).IsTotalQueryBound (32 + qCoins) ∧
  (PqxdhCorrelatedExtractFamily.randomGame client).IsTotalQueryBound (qCoins + 64 * cap) ∧
  PqxdhRecordLiftCtxProgramBounds.Weighted
    (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0) client (128 * cap) ∧
  PqxdhRecordLiftCtxProgramBounds.Weighted
    (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0) client (64 * cap)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (publicRespects : ∀ observation, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first observation))
variable (postCaps : Fin 3 → Nat)
variable (postRespects : ∀ observation result reveal,
  RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (after observation result reveal))
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional publicRespects postRespects in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual native family client has complete challenger and family-byte resources from original source and public/post budgets. -/
theorem prefix_family_resources (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (previous : P) (past : Archive) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat) :
    PrefixFamilyResources setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
        selected pairs publicKey challenge selectedAccept
        (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
          (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
        (after initial.public))
      (PrefixNativeCoins qSign caps qKeygen qEncap bounds budget postCaps) (PrefixLowCount bounds budget) :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.experiment_bills setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
    selected pairs publicKey challenge selectedAccept _ initial.created past _ _ _ _
    (prefix_source_client_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional bounds mode first after budget publicRespects postCaps postRespects initial previous past
      selected pairs publicKey challenge selectedAccept)
    (prefix_first_total setup bounds mode first budget publicRespects initial)
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional publicRespects postRespects in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The concrete complete Extract adversary derives its full preparation plus actual native source coin bill internally. -/
theorem prefix_extract_coins (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (previous : P) (past : Archive) (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
      bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin (PrefixExtractCoins qSign caps qKeygen qEncap bounds budget postCaps) :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.client_coins setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
    bounds mode first after budget previous past initial selectedAccept selected qKeygen qEncap
    (PrefixNativeCoins qSign caps qKeygen qEncap bounds budget postCaps) keygenBound encapBound
    (fun prepared => prefix_source_client_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional bounds mode first after budget publicRespects postCaps postRespects initial previous past
      selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val)
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional publicRespects postRespects in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete KEM-preparing Extract reduction has all four operational/challenger/family-byte bills without a caller native-client certificate. -/
theorem prefix_extract_resources (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (previous : P) (past : Archive) (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    PrefixFamilyResources setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
        bounds mode first after budget previous past initial selectedAccept selected)
      (PrefixExtractCoins qSign caps qKeygen qEncap bounds budget postCaps) (PrefixLowCount bounds budget) :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.experiment_bills setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
    bounds mode first after budget previous past initial selectedAccept selected _ _
    (prefix_extract_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional bounds mode first after budget publicRespects postCaps postRespects initial previous past selectedAccept selected)
    (prefix_first_total setup bounds mode first budget publicRespects initial)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixNativeCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixNativeCoins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixExtractCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixExtractCoins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixFamilyResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixFamilyResources
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_family_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_family_resources
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_extract_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_extract_coins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_extract_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_extract_resources
