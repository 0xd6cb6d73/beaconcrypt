-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBirth
/-! The actual Create action uses original sampling, provider creation and the literal inactive physical-owner append. Its local program decomposition preserves every old owner without inspecting its application. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State)

/-- Execute the original KEM create action at the retained complete provider state. -/
noncomputable def erasedKemCreate {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)
      (Nat × PqxdhKemIndCca.MlKem768PublicKey) :=
  erasedProviderWork (source := source)
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl .create)))

/-- The actual unselected KEM create callback preserves its real reply and complete projected state. -/
theorem kem_create_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem
          setup selected pairs publicKey challenge false (.inr (.inl .create))).run before =
      (erasedKemCreate (source := source) setup selected pairs publicKey challenge).run
        (slotView direction position before) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemProvider, erasedKemCreate] using
    provider_work_view direction position
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl .create))) before

/-- Appending the literal fresh inactive entry is quiet at every physical owner index. -/
theorem fresh_physical_quiet {n : Nat} (index : Nat) :
    physicalInitialLineage (n := n) [.inactive .fresh] index = false := by
  cases index <;> rfl

/-- The public Create program keeps old owners verbatim and appends the same generated owner. -/
theorem create_program_append {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
        (n := n) setup edPin mlPin keyId owners =
      (fun result => (.ok (some owners.length), owners ++ result.2)) <$>
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
          (n := n) (source := source) setup edPin mlPin keyId [] := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
  simp only [map_bind, map_pure, List.nil_append]


/-- The literal fresh append preserves every existing Native completion mask internally. -/
theorem native_append_fresh_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners ++ [.inactive .fresh]}}}} =
      replaceViewedPhysicalOwners (source := source) (before.server.world.world.owners ++ [.inactive .fresh])
        (nativeView direction position before) :=
  nativeView_physical_owners_append direction position before _ fresh_physical_quiet

/-- Canonical literal fresh physical-owner append, before its separate effect charge and runtime mask. -/
def erasedAppendFreshRaw {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) Nat := fun before =>
  let owners := before.1.1.1.world.world.owners
  pure (owners.length, commitViewedNative (source := source)
    (replaceViewedPhysicalOwners (source := source) (owners ++ [.inactive .fresh]) before.1.1) before)

/-- The actual raw append capability preserves its original index and full projected reached state. -/
theorem append_fresh_raw_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (edPin : Array U8 32#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability
            (.appendOwner keyId edPin .fresh))).run before =
      (erasedAppendFreshRaw (source := source)).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability,
    erasedAppendFreshRaw, StateT.run, map_pure, Prod.map_apply, id_eq,
    slotView_native_update, native_append_fresh_view]
  rfl


/-- Apply the actual primitive-only effect charge inside the complete original slot state. -/
def chargeSlotKind {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kind : PqxdhRecordLiftInterface.EffectKind) (before : State n source P KemSK) : State n source P KemSK :=
  let charged := RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind kind before.1.1.server.world.world
  (({before.1.1 with server := {before.1.1.server with world :=
    {before.1.1.server.world with world := charged}}}, before.1.2), before.2)

/-- Commit the identical effect charge at its retained primitive coordinate. -/
def chargeViewedSlotKind {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kind : PqxdhRecordLiftInterface.EffectKind) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK :=
  commitViewedNative (source := source)
    (replaceViewedPrimitive (source := source)
      (chargeViewedKind kind before.1.1.1.world.world.primitive) before.1.1) before

/-- The concrete effect charge preserves the full projection without a caller frame premise. -/
theorem slotView_charge_kind {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (kind : PqxdhRecordLiftInterface.EffectKind)
    (before : State n source P KemSK) :
    slotView direction position (chargeSlotKind kind before) =
      chargeViewedSlotKind (source := source) kind (slotView direction position before) := rfl

/-- Moving the actual charge into the entering concrete state preserves the same whole world computation. -/
theorem world_work_charge {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (kind : PqxdhRecordLiftInterface.EffectKind)
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A)
    (before : State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork
      (fun current => work.run (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind kind current))).run before =
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork work).run (chargeSlotKind kind before) := rfl

/-- The actual fresh append includes its original administrative charge and current-only mask. -/
def erasedAppendFresh {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) Nat := fun before =>
  Prod.map id (maskViewedSlot (source := source)) <$>
    (erasedAppendFreshRaw (source := source)).run (chargeViewedSlotKind (source := source) .administrative before)

/-- The full actual charged and masked fresh append preserves its real reply and reached state jointly. -/
theorem append_fresh_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (edPin : Array U8 32#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries
          (.inr (.appendOwner keyId edPin .fresh))).run before =
      (erasedAppendFresh (source := source)).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    finish_native_map, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries]
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects
  dsimp only [PqxdhRecordLiftInterface.effectKind]
  rw [world_work_charge, append_fresh_raw_view, slotView_charge_kind]
  rfl


section CreateQuery
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- Interpret only an actual allowed Create leaf using its exact original coin, provider or fresh append action. -/
noncomputable def erasedCreateAllowed (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed edPin keyId query) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)
      ((RegistrationNativeBeaconFrontend.Trusted n KemSK) query) := by
  rcases query with (coin | capability) | agreement | kem | early
  · exact erasedBeaconCoins (source := source) coin
  · cases capability with
    | peerPresent _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | ownerPresent _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | appendOwner _ _ _ => exact erasedAppendFresh (source := source)
    | advanceOwner _ _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | installServer _ _ _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | installBeacon _ _ _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | hash _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
  · simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
  · cases kem with
    | create => exact erasedKemCreate (source := source) setup selected pairs publicKey challenge
    | reveal _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
    | decapsulate _ _ => simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed
  · simp [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed] at allowed

/-- Each actual allowed Create leaf preserves the original reply jointly with the complete projected reached state. -/
theorem trusted_create_allowed_view
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed edPin keyId query)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
          setup checks representation created selected pairs publicKey challenge query).run before =
      (erasedCreateAllowed (source := source) setup selected pairs publicKey challenge edPin keyId query allowed).run
        (slotView direction position before) := by
  rcases allowed with ⟨coin, rfl⟩ | rfl | rfl
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted,
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins, erasedCreateAllowed] using
      congrFun (congrFun (beacon_coins_view direction position) coin) before
  · change Prod.map (id : (Nat × PqxdhKemIndCca.MlKem768PublicKey) → _) (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem
          setup selected pairs publicKey challenge false (.inr (.inl .create))).run before =
      (erasedKemCreate (source := source) setup selected pairs publicKey challenge).run
        (slotView direction position before)
    exact kem_create_view setup selected pairs publicKey challenge direction position before
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted,
      erasedCreateAllowed] using append_fresh_view edPin keyId direction position before
end CreateQuery

#guard_full_output_values erasedKemCreate includes [erasedProviderWork, RegistrationNativeSecretWordKemEarly.early]
#guard_full_output_values erasedAppendFresh includes [chargeViewedSlotKind, erasedAppendFreshRaw, maskViewedSlot]
#guard_full_output_values erasedCreateAllowed includes [erasedBeaconCoins, erasedKemCreate, erasedAppendFresh]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKemCreate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKemCreate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kem_create_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kem_create_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fresh_physical_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fresh_physical_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_program_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_program_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.native_append_fresh_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.native_append_fresh_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAppendFreshRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAppendFreshRaw
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.append_fresh_raw_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.append_fresh_raw_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeSlotKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeSlotKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeViewedSlotKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeViewedSlotKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_charge_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_charge_kind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_charge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAppendFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAppendFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.append_fresh_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.append_fresh_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreateAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreateAllowed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_allowed_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_allowed_view
