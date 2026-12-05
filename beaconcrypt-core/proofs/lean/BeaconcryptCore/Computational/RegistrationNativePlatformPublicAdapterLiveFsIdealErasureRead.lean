-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureKem
/-! Arbitrary transcript reads keep the exact native request and their own saved Native/provider snapshots. Receipt bookkeeping is projected by mapping each actual saved receipt independently. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (State WordRead)

/-- The complete concrete projected receipt carrier, fixed only at the type level. -/
abbrev WordReadViewType (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  ViewType (wordReadView (n := n) (source := source) (P := P) (KemSK := KemSK) .serverToBeacon 0)

/-- Appending an actual projected receipt keeps the complete current Native/provider and root-cache coordinates. -/
def appendViewedRead {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (receipt : WordReadViewType n source P KemSK) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK := ((before.1.1, before.1.2.1, before.1.2.2 ++ [receipt]), before.2)

/-- The entire chronological receipt append commutes with the actual saved-snapshot projection. -/
theorem slotView_appendRead {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (receipt : WordRead n source P KemSK)
    (before : State n source P KemSK) :
    slotView direction position ((before.1.1, before.1.2.1, before.1.2.2 ++ [receipt]), before.2) =
      appendViewedRead (source := source) (wordReadView direction position receipt)
        (slotView direction position before) := by
  simp only [slotView, wordView, appendViewedRead, List.map_append, List.map_cons, List.map_nil]

/-- The exact concrete owner view carrier, independent of the contents of its application field. -/
abbrev OwnerViewType (n : Nat) (source : RegistrationNativeMldsa.Source) (P : Type) :=
  ViewType (fun before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P ×
      RegistrationNativeBeaconFrontend.Owner source => beaconOwnerView .serverToBeacon 0 before.1 before.2)

/-- A disclosure-only owner representative; the erased suffix is never used to construct reached state. -/
def disclosureOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : OwnerViewType n source P) : RegistrationNativeBeaconFrontend.Owner source :=
  { pin := before.1
    identitySeed := before.2.1
    prekeyScalar := before.2.2.1
    prekeyPublic := before.2.2.2.1
    kemHandle := before.2.2.2.2.1
    kemPublic := before.2.2.2.2.2.1
    worldOwner := before.2.2.2.2.2.2.1
    phase := match before.2.2.2.2.2.2.2.1 with
      | .inl phase => phase
      | .inr completed => .established {control := completed.1, binding := completed.2.1, application := Slice.new U8}
    edHistory := before.2.2.2.2.2.2.2.2 }

/-- Liveness depends on the retained phase, never the erased established application. -/
theorem kemLive_disclosureOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive
        (disclosureOwner (n := n) (source := source) (P := P) (beaconOwnerView direction position before owner)) =
      RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner := by
  cases maskEq : eraseCompletedFor direction position before owner <;> cases phaseEq : owner.phase <;>
    simp [beaconOwnerView, beaconPhaseView, disclosureOwner, maskEq, phaseEq,
      RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive]

/-- Every actual phase disclosure ignores the erased established application, for the same supplied pool. -/
theorem phaseSecret_disclosureOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (pool : PqxdhLiveKemBirth.Pool KemSK) (field : RegistrationNativePlatformPublicAdapterLiveDisclosure.BeaconField)
    (direction : Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret pool field
        (disclosureOwner (n := n) (source := source) (P := P) (beaconOwnerView direction position before owner)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret pool field owner := by
  cases maskEq : eraseCompletedFor direction position before owner <;> cases phaseEq : owner.phase <;> cases field <;>
    simp [beaconOwnerView, beaconPhaseView, disclosureOwner, maskEq, phaseEq,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret]

/-- Reconstruct only a disclosure input; the actual reached-state map is maintained independently. -/
def disclosureNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeViewType n source P) : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P :=
  { server := before.1
    beacons := before.2.1.map (disclosureOwner (n := n) (source := source) (P := P))
    parsedAccepts := before.2.2.1
    roots := before.2.2.2.1
    platform := before.2.2.2.2 }

/-- The disclosure representative preserves the actual physical owner lookup at every projected state. -/
theorem kernel_disclosureNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (before : NativeViewType n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel owner (disclosureNative (source := source) before) =
      viewedKernel (source := source) owner before := by
  cases owner <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel,
    disclosureNative, viewedKernel, List.getElem?_map, Option.bind_map]
  rfl

/-- KEM-handle disclosure retains the actual optional owner, its liveness and its original handle. -/
theorem kemOf_disclosureNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position index : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemOf
        (disclosureNative (source := source) (nativeView direction position before)) index =
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemOf before index := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemOf, disclosureNative, nativeView,
    List.getElem?_map, Option.bind_map]
  congr 1
  funext owner
  change (if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive
      (disclosureOwner (n := n) (source := source) (P := P)
        (beaconOwnerView direction position before owner)) then
      some (disclosureOwner (n := n) (source := source) (P := P)
        (beaconOwnerView direction position before owner)).kemHandle else none) = _
  rw [kemLive_disclosureOwner]
  rfl

/-- The original policy is unchanged for every request and every supplied transcript. -/
theorem policy_disclosureNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (direction : Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy target transcript
        (disclosureNative (source := source) (nativeView direction position before)) request =
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy target transcript before request := by
  cases request <;> try rfl
  case beacon index field =>
    cases field <;> try rfl
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.policy, disclosureNative, nativeView,
      List.getElem?_map, Option.any_map, kemLive_disclosureOwner]

/-- The exact original policy and disclosure computation, evaluated on retained fields only. -/
noncomputable def erasedReadAfterPolicy {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : NativeViewType n source P) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy created credential target transcript request
    (disclosureNative (source := source) before)

/-- The complete free disclosure computation depends only on retained fields for every supplied transcript. -/
theorem read_after_policy_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (direction : Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P) :
    erasedReadAfterPolicy (KemSK := KemSK) created credential target transcript request
        (nativeView direction position before) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy (KemSK := KemSK)
        created credential target transcript request before := by
  have phase_lookup (index : Nat) (field : RegistrationNativePlatformPublicAdapterLiveDisclosure.BeaconField) :
      ((disclosureNative (source := source) (nativeView direction position before)).beacons[index]?).bind
          (fun owner => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
            (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK) field owner) =
        (before.beacons[index]?).bind (fun owner =>
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
            (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK) field owner) := by
    simp only [disclosureNative, nativeView, List.getElem?_map, Option.bind_map]
    congr 1
    funext owner
    exact phaseSecret_disclosureOwner _ field direction position before owner
  unfold erasedReadAfterPolicy RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy
  rw [policy_disclosureNative]
  congr 1
  cases request with
  | identity role =>
    cases role with
    | server => rfl
    | beacon index =>
      simp only [disclosureNative, nativeView, List.getElem?_map, Option.map_map]
      rfl
  | mldsa role => cases role <;> rfl
  | beacon index field =>
    cases field with
    | kem =>
      dsimp only
      rw [kemOf_disclosureNative]
    | prekey =>
      dsimp only
      exact congrArg (fun value =>
        (pure (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply.value value) :
          OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)))
        (phase_lookup index .prekey)
    | oneTime =>
      dsimp only
      exact congrArg (fun value =>
        (pure (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply.value value) :
          OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)))
        (phase_lookup index .oneTime)
  | tokenRoot handle => rfl
  | tokenInput handle => rfl
  | sendChain owner => simp only [kernel_disclosureNative, viewedKernel_nativeView]
  | receiveChain owner => simp only [kernel_disclosureNative, viewedKernel_nativeView]
  | skipped owner sequence => simp only [kernel_disclosureNative, viewedKernel_nativeView]

/-- Keep the real current-only mask and all actual saved snapshots while returning the original disclosure result. -/
noncomputable def erasedReadWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) := fun before => do
  let current := maskViewedSlot (source := source) before
  let reply ← simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries
    (erasedReadAfterPolicy created credential target transcript request current.1.1)
  pure (reply, current)

/-- Every actual arbitrary-transcript read has one original reply and complete projected reached state. -/
theorem read_word_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord
          created credential target transcript request).run before =
      (erasedReadWord (source := source) created credential target transcript request).run
        (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readQuery, erasedReadWord, StateT.run,
    bind_pure_comp, simulateQ_map, Functor.map_map, maskViewedSlot, slotView, wordView]
  rw [maskViewedNative_nativeView, read_after_policy_view]
  rfl

#guard_full_output_values erasedReadWord includes [erasedReadAfterPolicy, maskViewedSlot]
#guard_full_output_values read_after_policy_view includes [phaseSecret_disclosureOwner, policy_disclosureNative]
#guard_full_output_values disclosureOwner includes [Slice.new]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.WordReadViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.WordReadViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_appendRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_appendRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.OwnerViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.OwnerViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.disclosureOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.disclosureOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kemLive_disclosureOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kemLive_disclosureOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.phaseSecret_disclosureOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.phaseSecret_disclosureOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.disclosureNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.disclosureNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kernel_disclosureNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kernel_disclosureNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kemOf_disclosureNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kemOf_disclosureNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.policy_disclosureNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.policy_disclosureNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadAfterPolicy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadAfterPolicy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_after_policy_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_after_policy_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_word_view
