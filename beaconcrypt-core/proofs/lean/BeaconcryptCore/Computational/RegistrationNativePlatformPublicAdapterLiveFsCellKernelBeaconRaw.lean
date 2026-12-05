-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationBeaconBoundSource
import BeaconcryptCore.Computational.RawCtxCanonicalOpening
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen
/-! The initial Beacon record is already presented to the source as a decoded frame with an empty raw field. Changing only that private raw bookkeeping cannot change any actual CTX or AEAD operation. This does not construct an encoding or prove any decoder admission property. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw

/-- The opening input retains the exact real material, sender, sequence, AD and ciphertext payload. -/
def input (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (material : RatchetMaterial)
    (raw : Pqxdh.Bytes) : RawCtxWholeOwner.OpenInput :=
  ⟨material, 1#u64, ⟨raw, RegistrationBeaconBoundSource.frame descriptor, absBytes descriptor.binding.associated_data⟩⟩

/-- The actual first-opening source program does not inspect its private raw bookkeeping field. -/
theorem opening_raw (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (material : RatchetMaterial)
    (left right : Pqxdh.Bytes) : RawCtxSourceOpen.openInput (input descriptor material left) =
      RawCtxSourceOpen.openInput (input descriptor material right) := by
  unfold RawCtxSourceOpen.openInput
  cases parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload with
  | none => simp [input, parsed]
  | some slices =>
    simp only [input, parsed]
    split
    · simp only [RawCtxSourceOpen.openSlices, RawCtxSourceOpen.hashInput, RawCtxSourceOpen.baseInput]
      congr 1
      funext digest
      cases digest <;> rfl
    · rfl

/-- The actual target nonce and context do not depend on that field either. -/
theorem target_raw (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (material : RatchetMaterial)
    (left right : Pqxdh.Bytes) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload = some slices)
    (width : (absBytes descriptor.binding.associated_data).length = 151) :
    RawCtxCanonicalOpening.selectedTarget (input descriptor material left) slices parsed width =
      RawCtxCanonicalOpening.selectedTarget (input descriptor material right) slices parsed width := by
  rfl

/-- The complete source opening, shared hash cache and private bookkeeping agree after changing only raw framing. -/
theorem source_raw (crypto : Pqxdh.Crypto) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (material : RatchetMaterial) (left right : Pqxdh.Bytes) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload = some slices)
    (width : (absBytes descriptor.binding.associated_data).length = 151)
    (state : AdaptiveCtxCanonical.CanonicalState) :
    RawCtxCanonicalOpening.sourceOpening crypto (input descriptor material left)
        (RawCtxCanonicalOpening.selectedTarget (input descriptor material left) slices parsed width) state =
      RawCtxCanonicalOpening.sourceOpening crypto (input descriptor material right)
        (RawCtxCanonicalOpening.selectedTarget (input descriptor material right) slices parsed width) state := by
  unfold RawCtxCanonicalOpening.sourceOpening
  rw [opening_raw descriptor material left right, target_raw descriptor material left right slices parsed width]

#guard_full_output_values source_raw includes [opening_raw, target_raw]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.input
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.opening_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.opening_raw
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.target_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.target_raw
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.source_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw.source_raw
