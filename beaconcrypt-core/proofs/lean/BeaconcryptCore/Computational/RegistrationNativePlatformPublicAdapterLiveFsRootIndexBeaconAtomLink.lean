-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyAtom

/-! The Beacon public session link names the ciphertext of its successful Finish and its matching Build. The early KEM provider and the actual root-model KEM leaf return the reserved atom at the selected installed handle in either getter phase and either Accept mode. These local facts do not assert complete Beacon tag coverage. -/

open CoreModels OracleComp OracleSpec

set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom

open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativeSecretWordKemProvider (State ordinary pool)
open RegistrationNativeSecretWordKemEarly (early)
open RegistrationNativePlatformPublicAdapterLiveFsWitness (ownerSession)
open PqxdhDeploymentTranscript (finishOf buildOf)

def ciphertextOf (wire : RegistrationNativeWire.Wire) (raw : Pqxdh.Bytes) :=
  ((RegistrationNativeWire.ledgerCodec wire).read2 raw).bind (RegistrationNativeWire.ledgerCodec wire).ciphertext

/-- The linked session's published Build and the owner's successful Finish contain the same ciphertext. -/
theorem owner_session_ciphertext (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (owner session : Nat)
    (linked : ownerSession wire transcript owner = some session) :
    ∃ raw response ciphertext,
      finishOf transcript owner = some raw ∧
      buildOf transcript session = some response ∧
      ciphertextOf wire raw = some ciphertext ∧
      ciphertextOf wire response.serialized = some ciphertext := by
  unfold ownerSession at linked
  obtain ⟨raw, finished, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨ciphertext, read, found⟩ := Option.bind_eq_some_iff.mp linked
  have published : (buildOf transcript session).bind (fun response => ciphertextOf wire response.serialized) =
      some ciphertext := by
    have chosen := List.find?_some found
    exact of_decide_eq_true chosen
  obtain ⟨response, built, readBuilt⟩ := Option.bind_eq_some_iff.mp published
  exact ⟨raw, response, ciphertext, finished, built, read, readBuilt⟩

/-- The reserved challenge is an opaque decapsulation at its selected private key, in either getter phase. -/
theorem reserved_decapsulate {ι KemSK : Type} {base : OracleSpec ι} (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : State KemSK) (pair : MlKem768PublicKey × KemSK)
    (present : before.1.keys[selected]? = some pair) :
    (early baseImpl kem selected pairs publicKey challenge (.inr (.inl (.decapsulate selected challenge)))).run before =
      pure (some Word.atom,
        (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge) (some Word.atom) before.1, before.2)) := by
  rcases before with ⟨keys, phase⟩
  cases phase <;>
    simp only [early, ordinary, pool, StateT.run, present, and_self, ite_true, pure_bind, map_pure]


/-- The actual Beacon witness requires its own owner to hold the selected private creation handle. -/
theorem client_link_owner {n : Nat} {source : RegistrationNativeMldsa.Source} (crypto : Pqxdh.Crypto)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source)
    (owner : Nat) (linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.Link)
    (scope : snapshot.scope.handle = .owner owner)
    (found : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink crypto transcript snapshot = some linked) :
    (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[owner]? = some linked.creation := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink, scope,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨session, _, routed⟩ := found
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.link, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def] at routed
  obtain ⟨accept, _, key, _, creation, _, retained⟩ := routed
  split at retained
  · rename_i held
    cases Option.some.inj retained
    exact held
  · cases retained

/-- The Beacon client link names its own successful Finish and the matching published Build ciphertext. -/
theorem client_link_ciphertext {n : Nat} {source : RegistrationNativeMldsa.Source} (crypto : Pqxdh.Crypto)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source)
    (owner : Nat) (linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.Link)
    (scope : snapshot.scope.handle = .owner owner)
    (found : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink crypto transcript snapshot = some linked) :
    ∃ raw response ciphertext,
      finishOf transcript owner = some raw ∧
      buildOf transcript linked.session = some response ∧
      ciphertextOf (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) raw = some ciphertext ∧
      ciphertextOf (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) response.serialized = some ciphertext := by
  have session := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_link_session
    crypto transcript snapshot linked found).1
  have named : ownerSession (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript owner = some linked.session := by simpa only [scope] using session
  exact owner_session_ciphertext _ transcript owner linked.session named

/-- The root-model KEM leaf retains the early reserved decapsulation in either Accept mode. -/
theorem model_reserved_decapsulate {n : Nat} {ι KemSK E P Cache : Type} {base : OracleSpec ι}
    {source : RegistrationNativeMldsa.Source} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
      (n := n) (source := source) (E := E)) (StateT
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State
      (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (result : Option Word × RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State
      (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup ambient selected pairs publicKey challenge candidate root exposed
      (.inr (.inl (.inl (.inr (.inl (.decapsulate selected challenge))))))).run before)) :
    result.1 = some Word.atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run] at called
  have leaf : early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl (.decapsulate selected challenge))) before.1.2.1 =
      pure (some Word.atom, (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
        (some Word.atom) before.1.2.1.1, before.1.2.1.2)) :=
    reserved_decapsulate setup.baseImpl setup.kem selected pairs publicKey challenge before.1.2.1 pair present
  rw [leaf] at called
  simp only [map_pure, mem_support_pure_iff] at called
  exact congrArg Prod.fst called

#guard_full_output_values reserved_decapsulate includes [early, ordinary, pool]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.ciphertextOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ciphertextOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.owner_session_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms owner_session_ciphertext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.reserved_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms reserved_decapsulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms client_link_owner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms client_link_ciphertext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.model_reserved_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms model_reserved_decapsulate

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom
