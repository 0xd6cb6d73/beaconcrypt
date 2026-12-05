-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverCapture
/-! Same projected initial selection and original designation coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
variable {n : Nat} {Root KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- The same projected initial selection retains its actual source opening and public-key list. -/
theorem initial_source_dispatch_fields (f : Root → RatchetChain)
    (original : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK)
    (before : StateGI Root source KemSK) (projected : projI original = projCI f before)
    (held : DispatchH Root) (chosen : before.selected = some held) :
    ∃ saved, original.selected = some saved ∧ saved.session = held.session ∧
      saved.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic = held.view.roster.keys ∧
      original.transcript = before.transcript := by
  have selection := congrArg (fun state : StateGI RatchetChain source KemSK => state.selected) projected
  change original.selected.map dispatchI = before.selected.map (mapDispatchH f) at selection
  rw [chosen] at selection
  obtain ⟨saved, found, same⟩ := Option.map_eq_some_iff.mp selection
  refine ⟨saved, found, congrArg DispatchH.session same, ?_, congrArg (fun state => state.transcript) projected⟩
  have roster := congrArg (fun selected : DispatchH RatchetChain => selected.view.roster.keys) same
  simpa only [dispatchI, sourceView, mapDispatchH, mapView,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster] using roster

private theorem ordinal_canonical (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (session parsed : Nat) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) session parsed transcript =
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom wire session parsed transcript := by
  induction transcript generalizing parsed with
  | nil => rfl
  | cons first rest ih =>
    simp only [RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom]
    split
    · rfl
    · exact ih _

/-- Canonical frame writing changes no original parsed-Accept ordinal. -/
theorem initial_canonical_ordinal (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (session : Nat) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) transcript session =
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session :=
  ordinal_canonical wire transcript session 0

/-- Successful saved selectors identify the SAME retained producer's ordinal and authenticated key. -/
theorem initial_entry_coordinates (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (earlier later : List PqxdhDeploymentInterface.Entry) (session accepted : Nat)
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (entry : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry)
    (ordered : List.IsPrefix earlier later) (handle : entry.binding.handle = session)
    (ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) earlier session = some accepted)
    (key : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
        earlier session = some publicKey)
    (retained : ∃ raw, PqxdhDeploymentTranscript.acceptOf later entry.binding.handle = some raw ∧
      PqxdhDeploymentTranscript.candidateOf
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) raw =
          some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire later entry.binding.handle = some entry.ordinal ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate entry.binding.context.packet) =
        some (RegistrationRootInput.identity entry.binding.context.authenticated.registration,
          RegistrationRootInput.keys entry.binding.context.authenticated.registration)) :
    entry.ordinal = accepted ∧ RegistrationRootInput.pqKey
      entry.binding.context.authenticated.registration.beacon_pq_public_key = publicKey := by
  obtain ⟨raw, found, parsed, actualOrdinal, verified⟩ := retained
  have currentOrdinal := initial_parsed_ordinal_prefix
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) earlier later session accepted ordered ordinal
  rw [initial_canonical_ordinal, ← handle, actualOrdinal] at currentOrdinal
  refine ⟨Option.some.inj currentOrdinal, ?_⟩
  have currentKey := initial_encapsulation_key_prefix crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      earlier later session publicKey ordered key
  unfold RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey at currentKey
  simp only [← handle, found, Option.bind_eq_bind, Option.bind_some, parsed, verified] at currentKey
  exact Option.some.inj currentKey

#guard_full_output_values initial_source_dispatch_fields includes [Option.map_eq_some_iff, RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.projI]
#guard_full_output_values initial_canonical_ordinal includes [RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom]
#guard_full_output_values initial_entry_coordinates includes [initial_parsed_ordinal_prefix, initial_encapsulation_key_prefix]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_dispatch_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_dispatch_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_canonical_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_canonical_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_entry_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_entry_coordinates
