-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds

/-! The original single Prepared sampler is billed separately from physical startup and the supplied-Ready client. The chosen key, every other key and encapsulation use the original shared setup and selected index, under the approved primitive resource premises. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- The actual one Prepared draw before an initialized client has its original explicit public keygen/encapsulation bill. -/
theorem prepare_queries {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2).IsTotalQueryBound
      (qKeygen + qKeygen * budget.create + qEncap) :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.prepare_uniform setup budget.create target.2
    qKeygen qEncap keygenBound encapBound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.prepare_uniform]
