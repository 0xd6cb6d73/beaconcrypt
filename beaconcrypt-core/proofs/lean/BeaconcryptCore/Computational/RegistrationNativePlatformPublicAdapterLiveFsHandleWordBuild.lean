-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildPublish
/-! The original root-free Server frontend consumes one-use handles before every application gate and commits the original completion control on every result. Its AD hashing, pin selection, stateful reservation, occupancy check and dynamic opaque service keep their source order. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section Build
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The actual owned AD request uses the shared World capability hash. -/
noncomputable def adHashH : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun request => do
  let digest ← worldWorkH (effectsH (.inr (.hash (RegistrationInputs.hashBytes request))))
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

/-- Current source pin selection is pure and preserves the complete stored pin. -/
def pinSelectionH (pin : session.ServerAuthenticationPin) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)) := pure (.ok (.Some pin))

variable [primitives : AdapterSealPrimitive.Operations]

/-- The complete actual reference-only Build retains one-use consumption, source publication and reached-state frontend commit. -/
noncomputable def buildH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  frontendWorkH (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    adHashH pinSelectionH (platformWorkH reservePeer)
    (fun keyId => worldWorkH (effectsH (.inr (.peerPresent keyId))))
    (buildServiceH setup codec credential view failure allocation erased helper writer) handle application)

end Build
#guard_full_output_values buildH includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, frontendWorkH, buildServiceH]
#guard_full_output_values buildH excludes [renderNative, renderKernel]
#guard_full_output_values adHashH includes [effectsH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.pinSelectionH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.pinSelectionH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH
