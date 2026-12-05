-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureView
/-! Retain and update the actual KEM provider coordinate beside the complete Native, receipt and root-cache views. The operational upper KEM branch is derived from the original provider computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (State)

/-- The exact original provider carrier, without a replacement model or invariant. -/
abbrev ProviderStateType (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  ViewType (fun before : State n source P KemSK => before.1.2.1)

/-- The complete entering provider state is a retained coordinate. -/
def viewedProvider {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : SlotViewType n source P KemSK) : ProviderStateType n source P KemSK := before.1.2.1

/-- Commit only the actual reached provider state, preserving all Native and saved-receipt views. -/
def replaceViewedProvider {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : ProviderStateType n source P KemSK) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK := ((before.1.1, after, before.1.2.2), before.2)

theorem viewedProvider_slotView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    viewedProvider (source := source) (slotView direction position before) = before.1.2.1 := rfl

/-- The concrete provider replacement commutes with the complete current and saved view. -/
theorem slotView_commitProvider {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (after : ProviderStateType n source P KemSK)
    (before : State n source P KemSK) :
    slotView direction position ((before.1.1, after, before.1.2.2), before.2) =
      replaceViewedProvider (source := source) after (slotView direction position before) := rfl

/-- Run the original complete provider action from the retained original provider state. -/
noncomputable def erasedProviderWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A := fun before =>
  (fun result => (result.1, replaceViewedProvider (source := source) result.2 before)) <$>
    simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries
      (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.forwardCoins
        (work.run (viewedProvider (source := source) before)))

/-- The original provider lens preserves one joint reply and full projected reached state. -/
theorem provider_work_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork work)).run before =
      (erasedProviderWork (source := source) work).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork, erasedProviderWork,
    StateT.run, simulateQ_map, Functor.map_map]
  rfl

/-- The canonical upper KEM read executes the same actual Early reveal action. -/
noncomputable def erasedReadKem {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (handle : Nat) : StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) (Option KemSK) :=
  erasedProviderWork (source := source)
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl (.reveal handle))))

/-- Every actual KEM handle read has the same original reply and full projected reached state. -/
theorem read_kem_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (direction : Direction) (position handle : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem
          setup selected pairs publicKey challenge handle).run before =
      (erasedReadKem (source := source) setup selected pairs publicKey challenge handle).run
        (slotView direction position before) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemProvider, erasedReadKem] using
    provider_work_view direction position
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl (.reveal handle)))) before

#guard_full_output_values erasedProviderWork includes [viewedProvider, replaceViewedProvider]
#guard_full_output_values erasedReadKem includes [RegistrationNativeSecretWordKemEarly.early, erasedProviderWork]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ProviderStateType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ProviderStateType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedProvider
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedProvider
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedProvider_slotView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedProvider_slotView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_commitProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_commitProvider
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedProviderWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedProviderWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadKem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_kem_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_kem_view
