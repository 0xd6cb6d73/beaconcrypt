-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys
/-! The later material/CTX-stage executable asks for an ordinary76 cell and consumes only its known response or selected next/nonce marker. The key is an interpretation parameter solely on the source-comparison side. Literal addresses/private tables are not made available to the earlier parent Extract/HMAC observers by these equalities. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial
open PqxdhJointKdf PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable (Reply Request decode)

abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.Spec + AdaptiveCtxDynamicKnownKeys.Spec

def derive (request : SymmetricRatchetKdfRequest) : OracleComp Spec (RatchetChain × RawCtxSelectedMessageKey.Slot) :=
  decode <$> Spec.query (.inl ⟨.ordinary76, RawCtxKdfRequestTable.address request⟩)

noncomputable def full (key : RootOutput) : Reply → FullOutput
  | .known output => output
  | .selected next nonce => RawCtxKdfRequestTable.assemble (key, next, nonce)

/-- The SAME actual complete source decoder recovers every interpreted opaque reply, including its original nonce and next chain. -/
theorem decoded (key : RootOutput) (reply : Reply) :
    RawCtxInterpretedReceive.decodeResponse (RawCtxKdfRequestTable.fullResponse (full key reply)) =
      Prod.map id (RawCtxSelectedMessageKey.interpret key) (decode reply) := by
  cases reply with
  | known output => exact RawCtxFreshChainCut.decoded_parts output
  | selected next nonce =>
    rw [RawCtxFreshChainCut.decoded_parts]
    simp only [full, RawCtxKdfRequestTable.assemble, nextChain, material,
      PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv_symm_first,
      PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv_symm_second,
      PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv_symm_nonce,
      decode, Prod.map, id_eq, RawCtxSelectedMessageKey.interpret]

noncomputable def combined {m : Type → Type} [Monad m]
    (cells : QueryImpl RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.Spec m)
    (other : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec m) : QueryImpl Spec m
  | .inl request => cells request
  | .inr request => other request

/-- An arbitrary stateful cell implementation gives the identical source KDF value and complete backend effects under mathematical marker interpretation; the executable request has no key or future-test argument. -/
theorem derive_source {m : Type → Type} [Monad m] [LawfulMonad m]
    (cells : QueryImpl RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.Spec m)
    (other : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec m)
    (key : RootOutput) (request : SymmetricRatchetKdfRequest) :
    Prod.map id (RawCtxSelectedMessageKey.interpret key) <$>
      simulateQ (combined cells other) (derive request) =
      (fun reply => RawCtxInterpretedReceive.decodeResponse (RawCtxKdfRequestTable.fullResponse (full key reply))) <$>
        cells ⟨.ordinary76, RawCtxKdfRequestTable.address request⟩ := by
  simp only [derive, simulateQ_map, simulateQ_spec_query, combined, Functor.map_map]
  congr 1
  funext reply
  exact (decoded key reply).symm

/-- No earlier known response is changed by the selected-key interpretation, even if its bytes happen to alias that key. Such aliases remain a separate cryptographic event. -/
theorem known_full (key : RootOutput) (output : FullOutput) : full key (.known output) = output := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.decoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.decoded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.derive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.known_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial.known_full
