-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource
import BeaconcryptCore.Refinement.AdapterPublicServerBuildBody
import BeaconcryptCore.Refinement.RegistrationPublication
/-! Once the actual record writer has erased both retained application copies, equal-length choices have the same literal source hash/sign/publication/installer continuation. This result keeps arbitrary source callback failures and poststates. It does not justify replacement of real ciphertext by ideal ciphertext. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning
open BeaconcryptCore.Refinement

/-- The source hashes ciphertext and the retained public response fields, without a raw application operand. -/
theorem hash_request (pending :registration.ServerResponseHash) :
    ∃ request,pending.request=.ok request ∧RegistrationInputs.hashBytes request=
      PqxdhRefinement.absBytes pending.prefix++TranscriptAuthParts.absSlice pending.ciphertext++
        PqxdhRefinement.absBytes pending.assigned_id :=
  RegistrationPublication.server_hash_request_refines pending

/-- The literal ML signing request uses the selected public credential, domain and digest-derived input. -/
theorem signing_request (pending :registration.ServerResponseSigning) :
    pending.request=.ok
      ⟨pending.binding.server_pin.public_key,.Server,pending.input,authentication.SIGNING_CONTEXT⟩ :=rfl

section Source
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [PublicWrapperPlatform.Allocator]
variable [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable {m :Type→Type} [Monad m]
variable [localOps :LocalOperations (RustT m)] [containers :ContainerOperations (RustT m)]
variable [children :ChildOperations (RustT m)]

/-- Equality is derived at the extracted writer boundary and then used by the actual source sign/write/install body. All its source branches remain present. -/
theorem write_continuation (self :beaconcrypt_public_wrapper.server.Server)
    (candidate :pqxdh.ServerRegistrationCandidate) (binding :session.CompletedRegistrationBinding)
    (pending :record_effects.SealWrite) (left right :Slice U8)
    (same :left.length=right.length) (ciphertext :core.option.Option (Slice U8)) :
    AdapterPublicServerBuildBody.checked (m:=m) self
      (registration.ServerRecordWrite.resume
        ⟨⟨candidate,binding,left⟩,RegistrationNativePlatformPublicAdapterInitialPayloadSource.writePlaintext pending left⟩ ciphertext)
      (AdapterPublicServerBuildBody.sign self)=
    AdapterPublicServerBuildBody.checked (m:=m) self
      (registration.ServerRecordWrite.resume
        ⟨⟨candidate,binding,right⟩,RegistrationNativePlatformPublicAdapterInitialPayloadSource.writePlaintext pending right⟩ ciphertext)
      (AdapterPublicServerBuildBody.sign self) :=
  congrArg (fun result=>AdapterPublicServerBuildBody.checked (m:=m) self result (AdapterPublicServerBuildBody.sign self))
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_plaintext_equal_length candidate binding pending left right
      (RegistrationNativePlatformPublicAdapterInitialPayloadSource.length_read_eq left right same) ciphertext)

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.hash_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.hash_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.signing_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.signing_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.write_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSigning.write_continuation
