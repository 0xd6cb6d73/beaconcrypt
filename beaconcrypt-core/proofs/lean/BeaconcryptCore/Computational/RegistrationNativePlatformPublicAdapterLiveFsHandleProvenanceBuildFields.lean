-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceBeaconProgress
/-! Actual Build commits exactly the roster left by its selected one-use token take on every result, including conversion or publication failure. Its reached root cache and immutable receipts stay unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))



theorem build_fields (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support
      ((buildH setup codec credential view failure allocation erased reserve helper writer token application).run before)) :
    result.2.2 = before.2 ∧ result.2.1.2.2 = before.1.2.2 ∧
      result.2.1.1.roots = before.1.1.roots ∧
      result.2.1.1.server.sessions =
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before.1.1.server)).2.sessions := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  let starting : StateH n source P KemSK := ((maskNativeH before.1.1, before.1.2), before.2)
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_body_frame
    setup codec credential view failure allocation erased reserve helper writer token application starting actual first
  have roster := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrameWorld.build_sessions
    adHashH pinSelectionH (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
    (buildServiceH setup codec credential view failure allocation erased helper writer)
    token application (frontendPartH starting.1.1.server) starting actual first
  exact ⟨frame.cache, frame.reads, frame.roots, roster⟩

variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)

theorem typed_build_fields (token : Nat) (application : Option (Slice U8))
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option (U64 × Pqxdh.Bytes)) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((typedH cfg index exposed (.inr (.build token application))).run before)) :
    ReceiptProgress index before result.2 ∧
      result.2.2.1.1.server.sessions =
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before.2.1.1.server)).2.sessions := by
  simp only [typedH, lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  have fields := build_fields cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer token application before.2 actual first
  exact ⟨receiptProgress_fields index before _ fields.1 fields.2.1 rfl, fields.2.2.2⟩

theorem low_build_fields (parsed token : Nat) (payload : Option (Slice U8))
    (before : StateH n source P KemSK)
    (result : (Option PqxdhServerRegistrationPublication.Response × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) ∧
      result.2.1.1.server.sessions =
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before.1.1.server)).2.sessions := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run] at supported
  simp only [runObservedH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact typed_build_fields cfg index _ token _ ([], before) actual first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.build_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.build_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_build_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_build_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_build_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_build_fields
