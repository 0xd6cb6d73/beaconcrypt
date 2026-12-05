-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal
/-! Genuine KEM routing preserves every observed indexed operation and its full Native, pool and Book state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec liveRoot)
open RegistrationNativePlatformPublicAdapterArchivalWordModeEarly (RoutedSpec RootAmbient)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (Book)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
variable (selectedAccept : Nat)

noncomputable def other := RegistrationNativeKemRouting.publicAmbient setup.baseImpl setup.kem
  (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ambient extractImpl)

noncomputable def implementation := RegistrationNativeKemInterface.source setup.baseImpl setup.kem
  (RootAmbient (n := n) (source := source) (E := E) + RegistrationNativeKemInterface.EncapsulationSpec)
  (other setup ambient extractImpl)

/-- Either route executes the exact same genuine source callback with every operational, private-pool and persistent-Book effect. -/
theorem query_source (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : (Native (n := n) (source := source) (P := P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup ambient extractImpl)
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile (liveRoot setup checks query))).run before := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile
    RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile
  rw [QueryImpl.simulateQ_compose]
  exact RegistrationNativeKemRouting.program_source setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ambient extractImpl)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) _ before


/-- Arbitrary adaptive indexed programs retain the exact complete genuine source execution; failed, absent and nonmatching selected calls are included. -/
theorem program_source (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : (Native (n := n) (source := source) (P := P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup ambient extractImpl)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile
          (simulateQ (liveRoot setup checks) work))).run before := by
  have same : implementation setup ambient extractImpl ∘ₛ
      RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept =
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl ∘ₛ
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile ∘ₛ liveRoot setup checks) := by
    funext query current
    exact query_source setup checks ambient extractImpl selectedAccept query current
  rw [← QueryImpl.simulateQ_compose, same, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.program_source
