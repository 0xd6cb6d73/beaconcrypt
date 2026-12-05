-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The exact live indexed family and online KEM interpreter run the same private template. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (Book embedBook)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)

/-- The real correlated family executes the same internal template as the early KEM service, for any initial private Book. -/
theorem client_online (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) (book : Book)
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) = (do
        let before ← initial
        Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online setup ambient selected pairs publicKey challenge candidate)
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template)).run
            (embedBook book (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client_real setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct]
  apply bind_congr
  intro before
  have same := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.program_source setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate template
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) book)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using same
#guard_full_output_values client_online includes [
  RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client_real,
  RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric.client_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric.client_online
