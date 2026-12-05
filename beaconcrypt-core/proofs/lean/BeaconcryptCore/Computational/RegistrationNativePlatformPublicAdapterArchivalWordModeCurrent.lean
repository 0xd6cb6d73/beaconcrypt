-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
/-! The concrete early-provider/private-root-trace service instantiates generic Current composition internally. Complete typed Accept retains its exact returned token, full native/platform state and projected pre-clear root receipts in the same operational execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent (WordPool ActualPool privateProject)

noncomputable def configuration (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Services
      (KemSK := KemSK) (WPool := WordPool (n := n) (source := source) (P := P) (KemSK := KemSK))
      (APool := ActualPool (n := n) (source := source) (P := P) (KemSK := KemSK)) candidate ambient where
  project := privateProject setup.hmac candidate
  actualKernel := RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate exposed
  wordKernel := RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate exposed
  actual_other := (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration setup ambient selected pairs publicKey challenge candidate).actual_other
  word_other := (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration setup ambient selected pairs publicKey challenge candidate).word_other
  coupled := fun checks => RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.server_coupled setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate exposed checks


noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate exposed)

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate exposed)

/-- The actual token and all original root-request/Extract receipts are projected jointly from the same higher typed Accept execution and complete native/platform/provider state. -/
theorem typedAccept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.typedAccept_source candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate exposed) checks packet before



theorem symbolic_selected (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    symbolic setup ambient selected pairs publicKey challenge candidate true =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate := by
  funext query
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery) <;> rfl

theorem actual_selected (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    actual setup ambient selected pairs publicKey challenge candidate true =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate := by
  funext query
  rcases query with (ambientQuery | (poolQuery | key)) | (request | hmacQuery) <;> rfl


def WordQuiet : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inl (.inr (.inr _)))) => False
  | _ => True

def ActualQuiet : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inr (.inr _)) => False
  | _ => True

theorem symbolic_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (allowed : WordQuiet query) :
    symbolic setup ambient selected pairs publicKey challenge candidate exposed query =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate query := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery) <;>
    first | rfl | exact False.elim allowed

theorem actual_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (allowed : ActualQuiet query) :
    actual setup ambient selected pairs publicKey challenge candidate exposed query =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate query := by
  rcases query with (ambientQuery | (poolQuery | key)) | (request | hmacQuery) <;>
    first | rfl | exact False.elim allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.typedAccept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_quiet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent
