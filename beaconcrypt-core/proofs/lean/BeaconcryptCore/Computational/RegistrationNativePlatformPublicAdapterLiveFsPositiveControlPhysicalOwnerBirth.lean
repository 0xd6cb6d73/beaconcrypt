-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalRosterDriver
/-! Physical owner allocation and legal phase advancement retain the actual administrative charges and complete reached state. These physical slots are distinct from local Beacon indices and phases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
variable {n : Nat}

/-- Original physical allocation appends at the actual old roster length after exactly its administrative precharge. -/
theorem physical_append_owner_run (keyId : U64) (pin : Array U8 32#usize)
    (phase : InactivePhase) (before : WorldH n) :
    (effectsH (.inr (.appendOwner keyId pin phase))).run before =
      pure (before.owners.length, { chargeKindH .administrative before with
        owners := before.owners ++ [.inactive phase] }) := rfl

/-- A real legal physical phase transition updates its actual existing inactive slot and retains the original precharge and every other World coordinate. -/
theorem physical_advance_owner_run (index : Nat) (previous next : InactivePhase)
    (before : WorldH n) (found : before.owners[index]? = some (.inactive previous))
    (legal : PqxdhRecordLiftWorld.LegalAdvance previous next) :
    (effectsH (.inr (.advanceOwner index next))).run before =
      pure (true, { chargeKindH .administrative before with
        owners := before.owners.set index (.inactive next) }) := by
  change (match before.owners[index]? with
    | some (.inactive old) => if PqxdhRecordLiftWorld.LegalAdvance old next then
        pure (true, { chargeKindH .administrative before with
          owners := before.owners.set index (.inactive next) })
      else pure (false, chargeKindH .administrative before)
    | _ => pure (false, chargeKindH .administrative before)) = _
  simp only [found, legal, ↓reduceIte]

variable {P KemSK I : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- The actual trusted Create allocation reports the real physical slot and appends its fresh phase through the full masked H lift under any same interpreter. -/
theorem trusted_append_owner_receipt
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (keyId : U64) (pin : Array U8 32#usize)
    (before : StateH n source P KemSK) (result : Nat × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((trustedCreateH setup checks representation created selected pairs publicKey challenge
        (.inl (.inr (.appendOwner keyId pin .fresh)))).run before))) :
    result.1 = (physicalRosterH before).length ∧
      physicalRosterH result.2 = physicalRosterH before ++ [.inactive .fresh] := by
  simp only [trustedCreateH, finishNativeH, worldWorkH, nativeWorkH, StateT.run,
    Functor.map_map] at supported
  cases supported
  exact ⟨rfl, rfl⟩

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
variable {E : Type} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit E base)
local notation "trusted" => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
  cfg.pairs cfg.publicKey cfg.challenge

private theorem constructor_coins_physical_roster {A : Type}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (work : ProbComp A)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (result : A × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support (simulateQ cells
      ((simulateQ (fun coin => trusted (.inl (.inl coin))) work).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1 actual.2 result continued).trans
      (finished_effect_physical_roster cells (.inl coin) before actual trivial called)

private theorem constructor_kem_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (result : (Nat × PqxdhKemIndCca.MlKem768PublicKey) ×
      StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support (simulateQ cells
      ((trusted (.inr (.inr (.inl .create)))).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  change result ∈ support (simulateQ cells ((kemProviderH cfg.setup cfg.selected cfg.pairs cfg.publicKey
    cfg.challenge false (.inr (.inl .create))).run before)) at supported
  change result ∈ support (simulateQ cells ((providerWorkH
    (RegistrationNativeSecretWordKemEarly.early cfg.setup.baseImpl cfg.setup.kem cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge (.inr (.inl .create)))).run before)) at supported
  simp only [providerWorkH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2) same).trans rfl

/-- Every complete actual control Create ties its returned local owner to the freshly appended physical slot from that SAME execution and retains both original private draws. -/
theorem control_create_physical_owner
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (result : RustM (Option Nat) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support (simulateQ cells
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before))) :
    ∃ identity prekey born worldOwner,
      result.1 = .ok (some before.1.1.beacons.length) ∧
      result.2.1.1.beacons = before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner cfg.setup
        RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
        ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner] ∧
      worldOwner = (physicalRosterH before).length ∧
      physicalRosterH result.2 = physicalRosterH before ++ [.inactive .fresh] := by
  rw [control_create_run cfg edPin mlPin keyId before, simulateQ_map] at supported
  obtain ⟨actual, body, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
    mem_support_bind_iff, mem_support_pure_iff] at body
  obtain ⟨identity, identitySupport, prekey, prekeySupport, born, bornSupport, allocated, allocatedSupport, returned⟩ := body
  have identityFrame := constructor_coins_physical_roster cfg cells PqxdhJointIdentity.sampleSeed _ identity identitySupport
  have prekeyFrame := constructor_coins_physical_roster cfg cells PqxdhJointGapDh.sampleScalar identity.2 prekey prekeySupport
  have bornFrame := constructor_kem_physical_roster cfg cells prekey.2 born bornSupport
  have allocatedReceipt := trusted_append_owner_receipt cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge cells keyId edPin born.2 allocated allocatedSupport
  have prior : physicalRosterH born.2 = physicalRosterH before := bornFrame.trans (prekeyFrame.trans identityFrame)
  cases returned
  cases same
  refine ⟨identity.1, prekey.1, born.1, allocated.1, rfl, rfl, ?_, ?_⟩
  · exact allocatedReceipt.1.trans (congrArg List.length prior)
  · exact allocatedReceipt.2.trans (congrArg (fun owners => owners ++ [.inactive .fresh]) prior)

/-- The same actual Create result contains its returned local owner and that owner's genuine fresh physical slot; the two indices are related by allocation, not equated by assumption. -/
theorem control_create_physical_fresh
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (result : RustM (Option Nat) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support (simulateQ cells
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before))) :
    ∃ owner, result.1 = .ok (some before.1.1.beacons.length) ∧
      result.2.1.1.beacons[before.1.1.beacons.length]? = some owner ∧
      owner.worldOwner = (physicalRosterH before).length ∧
      (physicalRosterH result.2)[owner.worldOwner]? = some (.inactive .fresh) := by
  obtain ⟨identity, prekey, born, worldOwner, reply, owners, allocated, roster⟩ :=
    control_create_physical_owner cfg cells edPin mlPin keyId before result supported
  let owner := RegistrationNativeBeaconBirth.owner cfg.setup
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
    ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner
  have ownerIndex : owner.worldOwner = worldOwner := rfl
  refine ⟨owner, reply, ?_, ownerIndex.trans allocated, ?_⟩
  · simp only [owners, List.getElem?_concat_length]
    rfl
  · rw [ownerIndex, allocated, roster]
    simp only [List.getElem?_concat_length]

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_append_owner_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_append_owner_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_advance_owner_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_advance_owner_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_append_owner_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_append_owner_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_physical_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_physical_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_physical_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_physical_fresh
