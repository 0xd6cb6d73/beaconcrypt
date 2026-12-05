-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
/-! The concrete early-provider/private-root-trace service instantiates generic Current composition internally. Complete typed Accept retains its exact returned token, full native/platform state and projected pre-clear root receipts in the same operational execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev WordPool := RegistrationNativeSecretWordKemProvider.State KemSK ×
  List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK)
abbrev ActualPool := (PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) ×
  List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead (Native (n := n) (source := source) (P := P)) KemSK)

def privateProject (hmac : PqxdhSecretInputKdf.HmacSha512) (candidate : MlKemSharedSecret)
    (before : WordPool (n := n) (source := source) (P := P) (KemSK := KemSK)) : ActualPool (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (RegistrationNativeSecretWordKemProvider.evalState candidate before.1,
    before.2.map (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead hmac candidate))

private theorem actual_other (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
        selected pairs publicKey challenge candidate (.inl (.inl query)) =
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient (Pool := ActualPool (n := n) (source := source) (P := P) (KemSK := KemSK)) ambient (.inl (.primitive query)) := by
  funext before
  rcases before with ⟨native, early, past⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, Functor.map_map]
  rfl

private theorem word_other (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
        selected pairs publicKey challenge candidate (.inl (.inl query)) =
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient (Pool := WordPool (n := n) (source := source) (P := P) (KemSK := KemSK)) ambient (.inl (.primitive query)) := by
  funext before
  rcases before with ⟨native, early, past⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, Functor.map_map]
  rfl

noncomputable def configuration (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Services
      (KemSK := KemSK) (WPool := WordPool (n := n) (source := source) (P := P) (KemSK := KemSK))
      (APool := ActualPool (n := n) (source := source) (P := P) (KemSK := KemSK)) candidate ambient where
  project := privateProject setup.hmac candidate
  actualKernel := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
  wordKernel := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
  actual_other := actual_other setup ambient selected pairs publicKey challenge candidate
  word_other := word_other setup ambient selected pairs publicKey challenge candidate
  coupled := fun checks => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.server_coupled setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate checks

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate)

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate)

/-- The actual token and all original root-request/Extract receipts are projected jointly from the same higher typed Accept execution and complete native/platform/provider state. -/
theorem typedAccept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.typedAccept_source candidate setup.hmac ambient
    (configuration setup ambient selected pairs publicKey challenge candidate) checks packet before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
