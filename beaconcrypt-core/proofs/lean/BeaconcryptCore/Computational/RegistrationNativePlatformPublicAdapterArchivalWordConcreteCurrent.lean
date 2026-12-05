-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily
/-! The higher word/provider coupling is instantiated with the existing complete actual native/Current service. Pin, mandatory authentication, replay insertion, live stateful reservation, record helpers and writer parameters stay exactly those of that implementation. No ambient correspondence premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def ambient : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.Ambient (n := n) (source := source) (E := E))
    (StateT (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.Native (n := n) (source := source) (P := P)) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

local notation "nativeAmbient" => ambient setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- Complete actual typed Accept under the existing native source service retains its token and whole native/platform/provider poststate in the opaque-word execution. -/
theorem typedAccept_source (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.symbolic setup nativeAmbient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup nativeAmbient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.typedAccept_source setup nativeAmbient
    selected pairs publicKey challenge candidate checks packet before

/-- Real correlated-family interpretation runs the existing actual native pin/authentication/reservation/retention service and preserves the complete typed callback state. -/
theorem family_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
          (RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.ordinary setup nativeAmbient selected pairs publicKey challenge))
            (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup nativeAmbient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.typedAccept_real setup correct nativeAmbient
    selected pairs publicKey challenge candidate checks packet before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.typedAccept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.family_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.family_real

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
