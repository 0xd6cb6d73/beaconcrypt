-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordKem

/-! The original Early KEM service keeps its complete private pool and phase. Its probabilistic work changes only that provider coordinate; native state, permanent receipts and root-cache ordinal retain their exact association. Material slots do not participate in this service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Every original probabilistic draw is forwarded to the same external coin query. -/
def forwardCoins : QueryImpl unifSpec (OracleComp (Spec + unifSpec)) :=
  fun query => (Spec + unifSpec).query (.inr query)

/-- The actual slot-cell interpreter leaves a complete forwarded probabilistic computation unchanged. -/
theorem coins_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type} (work : ProbComp A) :
    simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
      (simulateQ forwardCoins work) = work := by
  have same : (implementation crypto world stop direction ordinal + CellService.coins) ∘ₛ forwardCoins =
      QueryImpl.id' unifSpec := by
    funext query
    rfl
  rw [← QueryImpl.simulateQ_compose, same, simulateQ_id']

/-- The literal original cell interpreter forwards those same coins for any world and stop. -/
theorem original_coins_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) {A : Type} (work : ProbComp A) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins work) = work := by
  have same : (CellService.impl crypto world stop + CellService.coins) ∘ₛ
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins = QueryImpl.id' unifSpec := by
    funext query
    rfl
  rw [← QueryImpl.simulateQ_compose, same, simulateQ_id']

/-- The original provider sampler keeps its reached poststate even when its optional reply is absent. -/
noncomputable def providerWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A) :
    StateT (State n source P KemSK) (OracleComp (Spec + unifSpec)) A := fun before =>
  (fun result => (result.1, ((before.1.1, (result.2, before.1.2.2)), before.2))) <$>
    simulateQ forwardCoins (work.run before.1.2.1)

/-- Full native/history/provider association agrees with the original source for every provider operation. -/
theorem provider_work_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        ((providerWork work).run before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH work).run
        (projectState key cache before)) := by
  simp only [providerWork, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH,
    StateT.run, simulateQ_map, coins_source, original_coins_source, Functor.map_map]
  rfl

/-- The literal Early service retains exposed and ordinary encapsulation routing without a new key sample. -/
noncomputable def kemProvider {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (RegistrationNativeSecretWordKemInterface.Routed KemSK)
      (StateT (State n source P KemSK) (OracleComp (Spec + unifSpec)))
  | .inr (.inr key) => if exposed then providerWork
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inr key)))
    else providerWork (StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)))
  | query => providerWork
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query)

/-- Optional read continuation asks the same original private provider handle. -/
noncomputable def kemQuery {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (handle : Nat) :
    StateT (State n source P KemSK) (OracleComp (Spec + unifSpec)) (Option KemSK) :=
  kemProvider setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))

/-- Every routed provider query preserves its exact reply and complete reached provider state. -/
theorem kem_provider_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        ((kemProvider setup selected pairs publicKey challenge exposed query).run before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemProviderH setup selected pairs publicKey
        challenge exposed query).run (projectState key cache before)) := by
  rcases query with query | (query | keyQuery)
  · exact provider_work_source crypto world stop direction ordinal key cache _ before
  · exact provider_work_source crypto world stop direction ordinal key cache _ before
  · cases exposed <;> exact provider_work_source crypto world stop direction ordinal key cache _ before

/-- The optional KEM read retains the actual pool transcript and poststate on every reply. -/
theorem kem_query_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (handle : Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        ((kemQuery setup selected pairs publicKey challenge handle).run before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemQueryH setup selected pairs publicKey
        challenge handle).run (projectState key cache before)) :=
  kem_provider_source setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))
    crypto world stop direction ordinal key cache before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.forwardCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.forwardCoins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.coins_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.coins_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.provider_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.provider_work_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_provider_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_provider_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_query_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kem_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.provider_work_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.coins_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
