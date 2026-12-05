-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish
/-! The complete root-reference Finish service realizes the actual corrected source callback, including its native/provider/root history and full owner/environment poststate. The private table is erased only in this operational equality. No successful-run premise, replacement sampler or omitted failure branch is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
variable {n : Nat} {I KemSK E P Auxiliary : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}

/-- Whole actual corrected Finish, from owner lookup and mandatory authentication through reference agreement and the first initial64/open/install boundary, has the literal real source interpretation on every branch. -/
theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E))
      (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (roots : Roots)
    (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : WordState (n := n) (source := mlSource) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((Prod.fst <$> (simulateQ
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source setup wire index packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run roots).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source]
  exact RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish_source
    setup ambient selected pairs publicKey challenge candidate wire index packet owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource.finish_source
