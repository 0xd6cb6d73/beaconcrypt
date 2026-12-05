-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields
/-! The native counterpart of each selected current-source read. Persistent private analysis fields are phase-guarded before any KEM-pool lookup, so historical native representation cannot resurrect a disposed source field. Source/native correspondences are local carrier obligations, not assumed whole-game equalities. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret BeaconField RecordOwner)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

/-- The source carrier projection removes only private provenance representation, never reconstructing a source object. -/
def objects (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.objects
    (RegistrationNativePlatformPublicAdapterStore.erase carrier.objects)

/-- Every actual current source kernel is its native owner/peer kernel under the maintained carrier. -/
theorem kernel_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current)
    (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner
      (objects view views joint created credential current carrier) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner current.1 := by
  exact match owner with
  | .serverPeer identifier => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_kernel
      view views joint created credential current carrier identifier
  | .beacon index => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_kernel
      view views joint created credential current carrier index

/-- Every advertised current-secret read has the internally derived native reply from the same maintained actual-source carrier. -/
theorem read_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current)
    (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
      (objects view views joint created credential current carrier) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request current.1 := by
  exact match request with
  | .identity .server => congrArg (fun seed => some (Secret.identity seed))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_fields
        view views joint created credential current carrier).1
  | .mldsa .server => congrArg (fun key => some (Secret.mldsa key))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_fields
        view views joint created credential current carrier).2
  | .identity (.beacon index) => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_identity
      view views joint created credential current carrier index
  | .mldsa (.beacon _) => by
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.beacon_mldsa_refused]
      rfl
  | .beacon index field => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_field
      view views joint created credential current carrier index field
  | .tokenRoot handle => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection
      view views joint created credential current carrier handle (fun token => Secret.chain token.agreement.root)
  | .tokenInput handle => RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection
      view views joint created credential current carrier handle (fun token => Secret.rootInput token.agreement.pending.root_key_input)
  | .sendChain owner => congrArg
      (Option.map (fun value : ratchet.concrete.ConcreteRatchetKernel => Secret.chain value.refined.send_chain))
      (kernel_source view views joint created credential current carrier owner)
  | .receiveChain owner => congrArg
      (Option.map (fun value : ratchet.concrete.ConcreteRatchetKernel => Secret.chain value.refined.receive_chain))
      (kernel_source view views joint created credential current carrier owner)
  | .skipped owner sequence => congrArg
      (fun selected : Option ratchet.concrete.ConcreteRatchetKernel => selected.bind fun value =>
        match RawCtxProtocolReveals.skippedKey value sequence with
        | .None => none
        | .Some material => some (Secret.material material))
      (kernel_source view views joint created credential current carrier owner)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source
