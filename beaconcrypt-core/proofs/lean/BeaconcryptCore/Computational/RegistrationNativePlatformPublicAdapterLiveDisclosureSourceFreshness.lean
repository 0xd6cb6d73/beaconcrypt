-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
/-! Exact current-source chain replies feed the byte-based record-material exposure history. These source controls do not yet constitute complete target eligibility or a confidentiality theorem. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- Positive source control: reading the actual later send chain preserves earlier record-material freshness precisely when its bytes are not blocked. -/
theorem source_send_fresh {R : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel) (selected : kernel views owner objects = some current)
    (blocked prior : List RatchetChain) (history : History source KemSK) :
    RecordFresh blocked prior (note (.sendChain owner) (read view views (.sendChain owner) objects) history) ↔
      RecordFresh blocked prior history ∧ current.refined.send_chain ∉ blocked := by
  rw [(chains_source view views owner objects current selected).1, later_chain]

/-- Positive source control in the receiving direction uses that direction's actual current field. -/
theorem source_receive_fresh {R : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel) (selected : kernel views owner objects = some current)
    (blocked prior : List RatchetChain) (history : History source KemSK) :
    RecordFresh blocked prior (note (.receiveChain owner) (read view views (.receiveChain owner) objects) history) ↔
      RecordFresh blocked prior history ∧ current.refined.receive_chain ∉ blocked := by
  rw [(chains_source view views owner objects current selected).2, later_chain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness.source_send_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness.source_send_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness.source_receive_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceFreshness.source_receive_fresh
