-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeTokenRootReceipt
import BeaconcryptCore.Computational.RegistrationNativeServerCollectedOperands
import BeaconcryptCore.Computational.RegistrationNativeRelatedFamily
/-! The actual native Server collector determines the first DH coordinate of its pre-clear root input. Successful collection itself derives availability of that coordinate. Protection follows from the actual selected public prekey coordinate, without root, DH or public-key injectivity and without supplying the protected predicate as a hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput
open PqxdhBeaconPhase2Preparation (Word32)
open PqxdhRootTableInitialization (rootArray)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The literal source IKM's first DH word is read after the fixed FF32 prefix. -/
theorem first_word (first second third fourth kem : Word32) :
    PqxdhJointGapDh.readDh 32
      (Pqxdh.pqxdhIKM (absBytes first) (absBytes second) (absBytes third) (absBytes fourth) (absBytes kem)) =
      some (PqxdhPhase2InputBytes.word first) := by
  simpa only [PqxdhJointGapDh.assemble, Pqxdh.pqxdhIKM, Pqxdh.padFF32, PqxdhPhase2InputBytes.word, List.Vector.toList] using
    PqxdhJointGapDh.read_first
      ⟨PqxdhPhase2InputBytes.word second, PqxdhPhase2InputBytes.word second,
        PqxdhPhase2InputBytes.word second, PqxdhPhase2InputBytes.word fourth, PqxdhPhase2InputBytes.word kem⟩
      (PqxdhPhase2InputBytes.word first) (PqxdhPhase2InputBytes.word third)

private theorem peer_root (value : List.Vector UInt8 32) :
    PqxdhPhase2GapDhSource.peer (rootArray value) = value := PqxdhPhase2InputBytes.word_rootArray value

/-- Literal successful source collection derives both the selected static-DH reply's presence and its exact first stored word. The other four coordinates retain their original values. -/
theorem collected_first (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (verified : PqxdhServerRootPreparation.Verified registration.InitPacket)
    (input : PqxdhServerRootPreparation.Inputs registration.InitPacket Unit Word32)
    (before after : RawCtxSharedPrimitive.SharedState RegistrationServerRoleBackend.State)
    (supported : (some input, after) ∈ support ((simulateQ
      (RegistrationAgreementShared.implementation setup.source (RegistrationServerRoleBackend.native setup checks representation seed))
      (simulateQ RegistrationAgreementRoot.callbacks (PqxdhServerRootPreparation.collectVerified verified))).run before))
    (selected : verified.keys.prekey = setup.dh.publicKey scalar) :
    setup.joint.staticDh seed (setup.dh.publicKey scalar) = some (PqxdhPhase2InputBytes.word input.first) := by
  obtain ⟨_ephemeral, _sampled, _pair, _encapsulated, _public, _ciphertext, _kem,
    _converted, _identity, first, _second, _third, _fourth, _state, _cache⟩ :=
    RegistrationNativeServerCollectedOperands.collect setup checks representation seed verified input before after supported
  rw [selected, peer_root] at first
  cases actual : setup.joint.staticDh seed (setup.dh.publicKey scalar) with
  | none => simp only [actual, Option.map_none, RegistrationAgreementRoot.nativeOption] at first; cases first
  | some value =>
    simp only [actual, Option.map_some, RegistrationAgreementRoot.nativeOption] at first
    have same : rootArray value = input.first := by injection first
    rw [← same, PqxdhPhase2InputBytes.word_rootArray]

/-- The actual native token's original pre-clear root input is protected under the selected source prekey coordinate. Collection, nonzero admission and actual byte assembly are consumed internally. -/
theorem receipt (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationServerFrontendCompiler.State n) (completed : agreement.ServerAgreement)
    (recorded : RegistrationNativeTokenRootReceipt.Input setup checks representation created packet authenticated before after completed)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar) :
    RegistrationNativeRelatedFamily.Protected (setup.joint.staticDh created.seed (setup.dh.publicKey scalar))
      (absBytes recorded.original.root_key_input.bytes) := by
  have first := collected_first setup checks representation created.seed scalar
    (RegistrationRootInput.verified packet authenticated) recorded.collected
    (RegistrationWorldAgreement.project before.world) recorded.atRoot recorded.supported selected
  rw [RegistrationNativeRelatedFamily.Protected, first, recorded.bytes,
    first_word, Option.isSome_some]
  exact ⟨rfl, rfl⟩

/-- The literal native agreement derives its own pre-clear protected input and installed source root. The local selected-prekey coordinate is the publication seam, not a protected-input or root-equality premise. -/
theorem agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationServerFrontendCompiler.State n) (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((RegistrationServerNativeSource.agree setup checks representation created packet authenticated).run before))
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar) :
    ∃ original : pqxdh.PendingServerRegistration,
      completed.pending = {original with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      RegistrationNativeRelatedFamily.Protected (setup.joint.staticDh created.seed (setup.dh.publicKey scalar))
        (absBytes original.root_key_input.bytes) ∧
      completed.root.bytes = RegistrationAgreementShared.rootResponse setup.source.crypto
        ⟨original.root_key_input.bytes, pqxdh.PQXDH_INFO⟩ := by
  obtain ⟨recorded⟩ := RegistrationNativeTokenRootReceipt.agree setup checks representation created
    packet authenticated completed before after supported
  exact ⟨recorded.original, congrArg agreement.ServerAgreement.pending recorded.completedEq,
    receipt setup checks representation created packet authenticated before after completed recorded scalar selected,
    RegistrationNativeTokenRootReceipt.Input.root setup checks representation created packet authenticated before after completed recorded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.first_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.first_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.collected_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.collected_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.agreement
