-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCreator
/-! Compose the original Create generation with the actual frontend-list append and current-state rejoin. No representative replaces the reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State Env envPart withEnv)

/-- Append the complete actual generated owner list to the existing mapped frontend list. -/
def appendViewedOwners {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (before : NativeViewType n source P) : NativeViewType n source P :=
  (before.1, before.2.1 ++ owners.map (fun owner => projectNewOwner direction position owner before),
    before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- Concrete full-list append retains every original coordinate and projects only the appended actual owners. -/
theorem nativeView_append_owners {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    nativeView direction position { before with beacons := before.beacons ++ owners } =
      appendViewedOwners direction position owners (nativeView direction position before) := by
  simp only [nativeView, appendViewedOwners, List.map_append]
  rfl

/-- Rejoin a local same-result owner/environment association before the actual setter mask. -/
theorem create_join_native_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (entering current : Native n source P)
    (added : RegistrationNativeBeaconFrontend.State source)
    (owners_same : current.beacons = entering.beacons)
    (environment_same : envPart current.server.world = envPart entering.server.world) :
    nativeView direction position
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative
        { (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current) with
          beacons := entering.beacons ++ added
          server := { (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current).server with
            world := withEnv
              (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current).server.world
              (envPart entering.server.world) } }) =
      maskViewedNative (source := source)
        (appendViewedOwners direction position added
          (nativeView direction position
            (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current))) := by
  have restore : withEnv
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current).server.world
      (envPart entering.server.world) =
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current).server.world := by
    rw [← environment_same]
    exact with_env_part _
  rw [← owners_same, restore]
  change nativeView direction position
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative
        { (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current) with
          beacons := (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative current).beacons ++ added }) = _
  rw [← maskViewedNative_nativeView, nativeView_append_owners]

section CreatorRun
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- Canonical Create uses the same original generation and appends its actual owners to the reached frontend list. -/
noncomputable def erasedCreate (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : Direction) (position : Nat) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) (RustM (Option Nat)) := do
  let before ← erasedGetNative
  let generated ← erasedCreateGeneration (source := source) setup selected pairs publicKey challenge edPin mlPin keyId
  let current ← erasedGetNative
  erasedPutNative (appendViewedOwners direction position generated.2 current)
  pure (.ok (some before.2.1.length))

/-- The canonical callback runs the same generation from the actual current mask and rejoins only its reached state. -/
theorem erased_create_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : SlotViewType n source P KemSK) :
    (erasedCreate (source := source) setup selected pairs publicKey challenge edPin mlPin keyId direction position).run before =
      (fun result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × SlotViewType n source P KemSK =>
        (.ok (some before.1.1.2.1.length),
          maskViewedSlot (source := source)
            (commitViewedNative (source := source)
              (appendViewedOwners direction position result.1.2
                (maskViewedSlot (source := source) result.2).1.1)
              (maskViewedSlot (source := source) result.2)))) <$>
        (erasedCreateGeneration (source := source) setup selected pairs publicKey challenge edPin mlPin keyId).run
          (maskViewedSlot (source := source) before) := by
  unfold erasedCreate
  simp only [StateT.run_bind]
  unfold erasedGetNative erasedPutNative
  simp only [StateT.run, pure_bind]
  rw [← bind_pure_comp]
  rfl

/-- The actual interpreted program at any old frontend list uses exactly the same original empty-list generation. -/
theorem create_original_program_run
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK) :
    (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
        (n := n) (source := source) setup edPin mlPin keyId owners)).run before =
      (fun result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK =>
        ((.ok (some owners.length), owners ++ result.1.2), result.2)) <$>
        (simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId [])).run before := by
  rw [create_program_append, simulateQ_map, StateT.run_map]

/-- Both old-list and complete extra-environment retention come from one actual interpreted original-program result. -/
theorem create_original_fields
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
        (n := n) (source := source) setup edPin mlPin keyId owners)).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧
      envPart result.2.1.1.server.world = envPart before.1.1.server.world := by
  rw [create_original_program_run] at supported
  obtain ⟨generated, generated_supported, same⟩ := mem_support_map_peel _ _ supported
  cases same
  exact ⟨create_generation_beacons setup selected pairs publicKey challenge checks representation created
      edPin mlPin keyId before generated generated_supported,
    create_generation_environment setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId before generated generated_supported⟩

/-- The complete original generation and its same-result frontend/environment rejoin realize the canonical callback without a caller frame. -/
theorem create_generation_join_view
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    (fun result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK =>
      (.ok (some before.1.1.beacons.length),
        slotView direction position
          ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative
            { (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative result.2.1.1) with
              beacons := before.1.1.beacons ++ result.1.2
              server := { (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative result.2.1.1).server with
                world := withEnv
                  (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative result.2.1.1).server.world
                  (envPart before.1.1.server.world) } }, result.2.1.2), result.2.2))) <$>
        (simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId [])).run (maskCurrentSlotState before) =
      (erasedCreate (source := source) setup selected pairs publicKey challenge edPin mlPin keyId direction position).run
        (slotView direction position before) := by
  rw [erased_create_run]
  have first_mask : maskViewedSlot (source := source) (slotView direction position before) =
      slotView direction position (maskCurrentSlotState before) := rfl
  rw [first_mask, ← create_generation_view setup selected pairs publicKey challenge
    checks representation created edPin mlPin keyId direction position (maskCurrentSlotState before)]
  simp only [Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  have owners_same := create_generation_beacons setup selected pairs publicKey challenge
    checks representation created edPin mlPin keyId (maskCurrentSlotState before) result supported
  have environment_same := create_generation_environment setup checks representation created
    selected pairs publicKey challenge edPin mlPin keyId (maskCurrentSlotState before) result supported
  have joined := create_join_native_view direction position before.1.1 result.2.1.1 result.1.2
    owners_same environment_same
  have slot_joined := congrArg
    (fun native => ((native, (slotView direction position result.2).1.2), result.2.2)) joined
  have length_same : (slotView direction position before).1.1.2.1.length = before.1.1.beacons.length := by
    change (before.1.1.beacons.map _).length = before.1.1.beacons.length
    simp only [List.length_map]
  rw [length_same]
  exact congrArg (fun state : SlotViewType n source P KemSK =>
    (pure ((.ok (some before.1.1.beacons.length) : RustM (Option Nat)), state) :
      OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec
        (RustM (Option Nat) × SlotViewType n source P KemSK))) slot_joined

end CreatorRun
#guard_full_output_values erasedCreate includes [erasedCreateGeneration, erasedGetNative, erasedPutNative, appendViewedOwners]
#guard_full_output_values create_generation_join_view includes [create_generation_beacons, create_generation_environment, create_join_native_view]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_append_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_append_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_join_native_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_join_native_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_create_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_create_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_original_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_original_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_original_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_original_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_join_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_join_view
