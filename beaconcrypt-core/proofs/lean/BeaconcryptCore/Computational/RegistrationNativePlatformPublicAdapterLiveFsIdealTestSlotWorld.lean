-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState

/-! Actual World callbacks retain native root handles and installed public kernels. Appending or advancing an inactive physical owner cannot manufacture, replace or remove an established kernel, including through public aliases. Every original result and reached state is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (KernelNext phaseKernel)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Root handles and every actual public kernel lookup are unchanged together. -/
def Stable (after before : Native n source P) : Prop :=
  after.roots = before.roots ∧ ∀ owner, kernel owner after = kernel owner before

/-- Literal physical-table preservation supplies the public root and kernel relation. -/
theorem stable_same (after before : Native n source P) (held : SameKernels after before) : Stable after before :=
  ⟨held.1, held.2.1⟩

/-- Metadata-only callback composition retains the same native root and kernel map. -/
theorem stable_trans (last middle first : Native n source P)
    (later : Stable last middle) (earlier : Stable middle first) : Stable last first :=
  ⟨later.1.trans earlier.1, fun owner => (later.2 owner).trans (earlier.2 owner)⟩

/-- Unchanged installed kernels satisfy every role-dependent old-kernel condition. -/
theorem stable_existing (after before : Native n source P) (held : Stable after before) : ExistingKernels after before := by
  intro owner current present
  exact ⟨current, (held.2 owner).trans present, fun _ aligned => aligned⟩

/-- Actual old-kernel transport composes on the same intermediate native state. -/
theorem existing_trans (last middle first : Native n source P)
    (later : ExistingKernels last middle) (earlier : ExistingKernels middle first) : ExistingKernels last first := by
  intro owner current present
  obtain ⟨next, found, advanced⟩ := earlier owner current present
  obtain ⟨final, located, continued⟩ := later owner next found
  exact ⟨final, located, fun direction held => continued direction (advanced direction held)⟩

/-- The current native mask retains the exact roots and public kernel map. -/
theorem stable_mask (after before : Native n source P) : Stable (maskNative after) before ↔ Stable after before := Iff.rfl

private theorem tables_stable (before : State n source P KemSK) (record : RecordState n)
    (server : record.server = before.1.1.server.world.world.server)
    (owners : record.owners = before.1.1.server.world.world.owners) :
    Stable (replaceRecord record before).1.1 before.1.1 := by
  refine ⟨rfl, ?_⟩
  intro owner
  cases owner <;> simp only [kernel, replaceRecord, server, owners]

/-- The original counted sampler changes only its uniform count and primitive state. -/
theorem sampled_tables (work : ProbComp A) (before : RecordState n)
    (result : A × RecordState n) (reached : result ∈ support ((sampled work).run before)) :
    result.2.server = before.server ∧ result.2.owners = before.owners := by
  simp only [sampled, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact ⟨rfl, rfl⟩

/-- The original public hash changes no stored peer or owner kernel. -/
theorem hash_tables (bytes : Pqxdh.Bytes) (before : RecordState n)
    (result : CtxDigest × RecordState n) (reached : result ∈ support ((publicHash bytes).run before)) :
    result.2.server = before.server ∧ result.2.owners = before.owners := by
  simp only [publicHash, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact ⟨rfl, rfl⟩

private theorem masked_effect (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (body : ∀ actual ∈ support ((effects query).run before.1.1.server.world.world),
      Stable (replaceRecord actual.2 before).1.1 before.1.1)
    (result : (EnvEffects n).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries query).run before)) :
    Stable result.2.1.1 before.1.1 := by
  dsimp only [Component.World.maskedQueries, Component.finishNative, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨masked, called, rfl⟩ := reached
  change masked ∈ support ((worldWork (effects query)).run before) at called
  rw [world_work_run, support_map] at called
  obtain ⟨actual, ran, rfl⟩ := called
  exact body actual ran

/-- The complete actual uniform callback retains roots and kernels through its original charge and mask. -/
theorem uniform (coin : unifSpec.Domain) (before : State n source P KemSK)
    (result : unifSpec.Range coin × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inl coin)).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inl coin) before ?_ result reached
  intro actual ran
  change actual ∈ support ((sampled (unifSpec.query coin : ProbComp _)).run
    (chargeKind (effectKind (n := n) (.inl coin)) before.1.1.server.world.world)) at ran
  have same := sampled_tables (unifSpec.query coin : ProbComp _)
    (chargeKind (effectKind (n := n) (.inl coin)) before.1.1.server.world.world) actual ran
  exact tables_stable before actual.2 same.1 same.2

/-- The complete actual hash callback retains roots and kernels through its charge and current mask. -/
theorem public_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inr (.hash bytes)) before ?_ result reached
  intro actual ran
  change actual ∈ support ((publicHash bytes).run
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world)) at ran
  have same := hash_tables bytes
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) actual ran
  exact tables_stable before actual.2 same.1 same.2

/-- Peer presence leaves the actual installed native kernel map unchanged. -/
theorem peer_present (keyId : U64) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.peerPresent keyId))).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inr (.peerPresent keyId)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  exact tables_stable before _ rfl rfl

/-- Owner presence leaves the actual installed native kernel map unchanged. -/
theorem owner_present (owner : Nat) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.ownerPresent owner))).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inr (.ownerPresent owner)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  exact tables_stable before _ rfl rfl

private theorem inactive_append (owners : List (Phase Kernel)) (phase : InactivePhase) (index : Nat) :
    ((owners ++ [.inactive phase])[index]?).bind phaseKernel = (owners[index]?).bind phaseKernel := by
  induction owners generalizing index with
  | nil => cases index <;> rfl
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index

private theorem getter_phase (entry : Option (Phase Kernel)) :
    (match entry with | some (.established _ current) => some current | _ => none) =
      entry.bind phaseKernel := by
  cases entry with
  | none => rfl
  | some phase => cases phase <;> rfl

/-- Appending an inactive owner preserves every public kernel lookup, including existing aliases and missing routes. -/
theorem append_owner (sender : U64) (identity : RawCtxServerRouting.Identity) (phase : InactivePhase)
    (before : State n source P KemSK) (result : Nat × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.appendOwner sender identity phase))).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inr (.appendOwner sender identity phase)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  refine ⟨rfl, ?_⟩
  intro owner
  cases owner with
  | serverPeer keyId => rfl
  | beacon index =>
      cases route : before.1.1.beacons[index]? with
      | none => simp only [kernel, replaceRecord, route, Option.bind_none]
      | some selected =>
          simp only [kernel, replaceRecord, route, Option.bind_some, chargeKind]
          exact (getter_phase _).trans ((inactive_append before.1.1.server.world.world.owners phase selected.worldOwner).trans (getter_phase _).symm)

private theorem inactive_set (owners : List (Phase Kernel)) (index target : Nat) (old phase : InactivePhase)
    (selected : owners[target]? = some (.inactive old)) :
    ((owners.set target (.inactive phase))[index]?).bind phaseKernel = (owners[index]?).bind phaseKernel := by
  by_cases same : target = index
  · subst index
    rw [List.getElem?_set_self', selected]
    rfl
  · rw [List.getElem?_set_ne same]

private theorem advance_stable (before : State n source P KemSK) (owner : Nat) (old phase : InactivePhase)
    (selected : before.1.1.server.world.world.owners[owner]? = some (.inactive old)) :
    Stable (replaceRecord { chargeKind .administrative before.1.1.server.world.world with
      owners := before.1.1.server.world.world.owners.set owner (.inactive phase) } before).1.1 before.1.1 := by
  refine ⟨rfl, ?_⟩
  intro publicOwner
  cases publicOwner with
  | serverPeer keyId => rfl
  | beacon index =>
      cases route : before.1.1.beacons[index]? with
      | none => simp only [kernel, replaceRecord, route, Option.bind_none]
      | some picked =>
          simp only [kernel, replaceRecord, route, Option.bind_some]
          exact (getter_phase _).trans ((inactive_set before.1.1.server.world.world.owners picked.worldOwner owner old phase selected).trans (getter_phase _).symm)

/-- Original legal, refused and missing-owner advances preserve every established public kernel and root. -/
theorem advance_owner (owner : Nat) (phase : InactivePhase) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.advanceOwner owner phase))).run before)) :
    Stable result.2.1.1 before.1.1 := by
  apply masked_effect (.inr (.advanceOwner owner phase)) before ?_ result reached
  intro actual ran
  dsimp only [effects, capability, StateT.run] at ran
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
      simp only [chargeKind, selected, support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact tables_stable before _ rfl rfl
  | some current =>
      cases current with
      | inactive previous =>
          by_cases legal : PqxdhRecordLiftWorld.LegalAdvance previous phase
          · simp only [chargeKind, selected, legal, ite_true, support_pure, Set.mem_singleton_iff] at ran
            subst actual
            exact advance_stable before owner previous phase selected
          · simp only [chargeKind, selected, legal, ite_false, support_pure, Set.mem_singleton_iff] at ran
            subst actual
            exact tables_stable before _ rfl rfl
      | established shell current =>
          simp only [chargeKind, selected, support_pure, Set.mem_singleton_iff] at ran
          subst actual
          exact tables_stable before _ rfl rfl

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- The actual classical auxiliary backend retains all public kernel getters and native root handles. -/
theorem auxiliary (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.auxiliary work).run before)) :
    Stable result.2.1.1 before.1.1 := by
  dsimp only [ServerAccept.auxiliary, finishNative, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact ⟨rfl, fun _ => rfl⟩

/-- Every actual Server classical primitive uses the same auxiliary-only backend. -/
theorem primitive (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : State n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.primitive setup checks representation seed query).run before)) :
    Stable result.2.1.1 before.1.1 := auxiliary _ before result reached

/-- The actual request journal updates only the request list at its original Get and Put boundaries. -/
theorem journal (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.journal request).run before)) :
    Stable result.2.1.1 before.1.1 := by
  simp only [ServerAccept.journal, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨current, got, continued⟩ := reached
  have returned := (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native
    before (reference := before.1.1) ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ current got).1
  apply stable_same
  apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.put_native _ ?_ current.2 result continued
  exact returned

/-- Original provider work retains every private outcome and poststate while keeping roots and installed kernels. -/
theorem provider (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.provider work).run before)) :
    Stable result.2.1.1 before.1.1 := by
  dsimp only [Component.provider, cellWork, providerWork, StateT.run] at reached
  rw [simulateQ_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact ⟨rfl, fun _ => rfl⟩

/-- Actual ordinary and exposed KEM routes use that same provider-only callback on every branch. -/
theorem routed_kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    Stable result.2.1.1 before.1.1 := by
  cases query with
  | inl request => exact provider _ before result reached
  | inr request =>
      cases request with
      | inl request => exact provider _ before result reached
      | inr key =>
          cases exposed <;>
            simp only [routedKem, kemProvider, Bool.false_eq_true, ite_false, ite_true] at reached <;>
            exact provider _ before result reached

/-- An optional secret read retains the same literal entered provider route and native roots. -/
theorem read_kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (handle : Nat)
    (before : State n source P KemSK) (result : Option KemSK × State n source P KemSK)
    (reached : result ∈ support ((readKem setup selected pairs publicKey challenge handle).run before)) :
    Stable result.2.1.1 before.1.1 :=
  routed_kem setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.Stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.Stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.peer_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.peer_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.owner_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.owner_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.append_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.append_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.advance_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.advance_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.auxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.auxiliary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.primitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.routed_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.routed_kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.read_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.read_kem

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables includes [
  mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables includes [
  mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.uniform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.append_owner includes [
  support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.advance_owner includes [
  support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.auxiliary includes [
  support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.primitive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.auxiliary]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.journal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.provider includes [
  support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.routed_kem includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.provider]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.read_kem includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.routed_kem]
