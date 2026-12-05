-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic
import BeaconcryptCore.Computational.RawCtxSelectedParentTable
/-! A replay of the selected predecessor returns an opaque child marker rather than disclosing the hidden chain as a known value. The same complete predecessor row and prior lookup serve both directions, aliases and cycles. Dynamic AEAD, commitment, writer and platform behavior remain on the original backend, and every KDF callback retains its original native charge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic
open RawCtxSelectedChain (Slot Kernel interpret nativeKernel)
open RawCtxChainInterpretation
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

noncomputable def nativeBackend (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl request => fun before => pure
      (RawCtxKdfRequestTable.fullResponse (RawCtxSelectedParentTable.lookup prior entry target (RawCtxKdfRequestTable.address request)),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)
  | .inr request => backend (.inr request)

noncomputable def derive (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse)
    (slot : Slot) : StateT PqxdhRecordLiftWorld.Primitive m (Slot × RatchetMaterial) := fun before =>
  pure (RawCtxSelectedParentTable.step prior entry challenge slot,
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)

noncomputable def receiveLabels
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Slot Slot RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl slot => derive prior entry challenge slot
  | .inr pending => receiveNative backend (.inr (RawCtxInterpretedOpening.toNative
      (mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def sendLabels
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) :
    QueryImpl (RawCtxChainSend.SendSpec Slot Slot RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl slot => derive prior entry challenge slot
  | .inr pending => sendNative backend (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

theorem receive_kdf
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$>
      receiveNative (nativeBackend backend prior entry target)
        (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) slot))) =
      (fun reply => (interpret (RawCtxFreshChainCut.concreteChain target) reply.1, reply.2)) <$>
        receiveLabels backend prior entry
          (RawCtxKdfRequestTable.fullResponse (RawCtxSelectedParentTable.lookup prior entry target
            (RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain target))))) (.inl slot) := by
  simp only [receiveNative, QueryImpl.compose, RawCtxWholeOwner.adapter,
    RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter, RawCtxMixedOwner.receiveLift,
    OracleSpec.query, simulateQ_query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map]
  funext before
  simp only [map_apply, nativeBackend, receiveLabels, derive, map_pure, Prod.map_def, id_eq]
  exact congrArg (fun value => pure (value,
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before))
    (RawCtxSelectedParentTable.step_table prior entry target slot)

theorem send_kdf
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$>
      sendNative (nativeBackend backend prior entry target)
        (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) slot))) =
      (fun reply => (interpret (RawCtxFreshChainCut.concreteChain target) reply.1, reply.2)) <$>
        sendLabels backend prior entry
          (RawCtxKdfRequestTable.fullResponse (RawCtxSelectedParentTable.lookup prior entry target
            (RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain target))))) (.inl slot) :=
  receive_kdf backend prior entry target slot

private theorem opening_lift
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) :
    (nativeBackend backend prior entry target ∘ₛ (RawCtxMixedOwner.receiveLift ∘ₛ RawCtxSourceOpen.openLift)) =
      (backend ∘ₛ (RawCtxMixedOwner.receiveLift ∘ₛ RawCtxSourceOpen.openLift)) := by
  funext query
  rcases query with hash | opening <;>
    simp only [QueryImpl.compose, RawCtxSourceOpen.openLift, RawCtxMixedOwner.receiveLift,
      simulateQ_spec_query, nativeBackend]

private theorem opening_backend
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (input : RawCtxWholeOwner.OpenInput) :
    (nativeBackend backend prior entry target ∘ₛ RawCtxMixedOwner.receiveAdapter) (.inr input) =
      (backend ∘ₛ RawCtxMixedOwner.receiveAdapter) (.inr input) := by
  simp only [QueryImpl.compose, RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter]
  simp only [← QueryImpl.simulateQ_compose]
  rw [opening_lift]

theorem receive_open
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (challenge : RatchetKdfResponse)
    (pending : RawCtxInterpretedOpening.Opening Slot Slot RatchetMaterial RawCtxWholeOwner.OpenContext) :
    receiveNative (nativeBackend backend prior entry target) (.inr (RawCtxInterpretedOpening.toNative
      (mapOpeningChains (interpret (RawCtxFreshChainCut.concreteChain target))
        (interpret (RawCtxFreshChainCut.concreteChain target)) pending))) =
      receiveLabels backend prior entry challenge (.inr pending) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_open
    (nativeBackend backend prior entry target) (RawCtxFreshChainCut.concreteChain target) challenge pending]
  change receiveNative (nativeBackend backend prior entry target)
      (.inr (RawCtxInterpretedOpening.toNative (mapOpeningChains
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending))) =
    receiveNative backend
      (.inr (RawCtxInterpretedOpening.toNative (mapOpeningChains
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))
  unfold receiveNative
  simp only [QueryImpl.compose, RawCtxWholeOwner.adapter]
  split
  · simp only [simulateQ_pure]
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, opening_backend]


private theorem sealing_lift
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) :
    (nativeBackend backend prior entry target ∘ₛ (RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)) =
      (backend ∘ₛ (RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)) := by
  funext query
  rcases query with sealing | (hash | frame) <;>
    simp only [QueryImpl.compose, RawCtxSourceSeal.sealLift, RawCtxMixedOwner.sendLift,
      simulateQ_spec_query, nativeBackend]

private theorem sealing_backend
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (input : RawCtxSourceSend.SealInput) :
    (nativeBackend backend prior entry target ∘ₛ RawCtxMixedOwner.sendAdapter) (.inr input) =
      (backend ∘ₛ RawCtxMixedOwner.sendAdapter) (.inr input) := by
  simp only [QueryImpl.compose, RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter]
  simp only [← QueryImpl.simulateQ_compose]
  rw [sealing_lift]

theorem send_seal
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (challenge : RatchetKdfResponse)
    (pending : RawCtxChainSend.Seal Slot Slot RatchetMaterial RawCtxSourceSend.SealContext) :
    sendNative (nativeBackend backend prior entry target) (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (interpret (RawCtxFreshChainCut.concreteChain target))
        (interpret (RawCtxFreshChainCut.concreteChain target)) pending))) =
      sendLabels backend prior entry challenge (.inr pending) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_seal
    (nativeBackend backend prior entry target) (RawCtxFreshChainCut.concreteChain target) challenge pending]
  change sendNative (nativeBackend backend prior entry target)
      (.inr (RawCtxInterpretedSend.nativeSeal (RawCtxChainSend.nativeSeal
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending))) =
    sendNative backend
      (.inr (RawCtxInterpretedSend.nativeSeal (RawCtxChainSend.nativeSeal
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))
  unfold sendNative
  simp only [QueryImpl.compose, RawCtxSourceSend.adapter, simulateQ_bind, simulateQ_pure, simulateQ_spec_query]
  congr 1
  exact sealing_backend backend prior entry target _

variable {P : Type}

theorem predecessor (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) (chain : RatchetChain)
    (same : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest chain) = entry.address)
    (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    ((derive (m := StateT P ProbComp) prior entry challenge (.known chain)).run before).run previous =
      pure (((.hidden, RawCtxFreshChainCut.concreteMaterial entry.material),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before), previous) := by
  change (pure ((RawCtxSelectedParentTable.step prior entry challenge (.known chain),
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before), previous) : ProbComp _) = _
  simp only [RawCtxSelectedParentTable.step, same, ite_true]

theorem derive_uniform (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) (slot : Slot)
    (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (((derive (m := StateT P ProbComp) prior entry challenge slot).run before).run previous).IsTotalQueryBound 0 := by
  trivial

variable {I KemSK E Reader Response : Type} {base : OracleSpec I}

theorem backend_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (address : PqxdhJointKdf.JointKdfAddress) :
    nativeBackend (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      (productionStream setup.source.crypto)
      (RawCtxSelectedParentEntry.fromOutput address (productionStream setup.source.crypto address))
      (PqxdhOrderedChainHybrids.nextChain (productionStream setup.source.crypto address)) =
      RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve := by
  funext query before
  cases query with
  | inr query => rfl
  | inl request =>
      simp only [nativeBackend, RawCtxSelectedParentTable.lookup_source,
        RawCtxKdfRequestTable.fullResponse_source]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.receive_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.receive_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.send_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.send_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.receive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.send_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.predecessor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.derive_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.derive_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.backend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.backend_source
