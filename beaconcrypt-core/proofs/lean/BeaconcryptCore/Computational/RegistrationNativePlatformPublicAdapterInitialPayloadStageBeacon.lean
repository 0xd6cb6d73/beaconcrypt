-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconMaterialFrontend
/-! Current Beacon material completion keeps its literal charge, abort, owner-phase and installation controller. Only the selected reference substitutes the key-free initial opening client. Known branches retain the full original source opening without introducing a nonce filter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler (Spec ctx effects)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
variable {n : Nat} {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def environment : QueryImpl (EnvEffects n) (OracleComp (Spec n)) := fun query => effects (.inl query)

noncomputable def known (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n)) (RustM (Option Pqxdh.Bytes)) :=
  RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready (.known output)

noncomputable def other (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (reference : Reference n) (knownKey : CtxRomAuth.CtxKey) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n)) (RustM (Option Pqxdh.Bytes)) :=
  RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready
    (.hidden ⟨reference.slot, (knownKey, reference.nonce)⟩)

noncomputable def selected (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (reference : Reference n) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n)) (RustM (Option Pqxdh.Bytes)) := do
  let _ ← StateT.lift (RegistrationBeaconMaterialRead.charge .initialKdf)
  let _ ← if RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
    then StateT.lift (RegistrationBeaconMaterialRead.charge .ratchetKdf) else pure ()
  let opened ← StateT.lift (StateT.lift (simulateQ ctx
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor reference.nonce RegistrationBeaconSeed.fixedSeed)))
  RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden reference.slot) opened

noncomputable def branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) : Choice n →
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (OracleComp (Spec n)) (RustM (Option Pqxdh.Bytes))
  | .known output => known crypto writer owner ready output
  | .hidden reference => if reference.slot.val = selectedSlot then selected owner ready reference
      else other crypto writer owner ready reference (knownKeys reference.slot.val)

/-- Known material executes the actual current material frontend with all malformed, authentication and opening branches unchanged. -/
theorem known_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (output : PqxdhServerAuthKeySchedule.Output) :
    known (n := n) (Auxiliary := Auxiliary) crypto writer owner ready output =
      RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready (.known output) := rfl

/-- No executable Beacon branch reads the selected entry of the simulator's known-key table. -/
theorem selected_cell_erased (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (choice : Choice n) :
    branch (Auxiliary := Auxiliary) crypto writer selectedSlot (Function.update knownKeys selectedSlot replacement) owner ready choice =
      branch crypto writer selectedSlot knownKeys owner ready choice := by
  cases choice with
  | known output => rfl
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [branch, ite_eq_left same]
    · simp only [branch, ite_eq_right same, Function.update_of_ne same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected_cell_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected_cell_erased
