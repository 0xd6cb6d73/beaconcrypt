-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly
/-! Selecting the public Accept ordinal changes only the private KEM route. Under genuine KEM semantics, the routed complete archival client is exactly the original current source run with its full Native/platform/pool/Book state and normalized reveal/post observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec root)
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
theorem query_source (query : (Spec (n := n) (source := source)).Domain)
    (before : (Native (n := n) (source := source) (P := P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup ambient extractImpl)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile setup checks selectedAccept query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile (root setup checks query))).run before := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile
    RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile
  rw [QueryImpl.simulateQ_compose]
  exact RegistrationNativeKemRouting.program_source setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ambient extractImpl)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed selectedAccept query) _ before


/-- Arbitrary adaptive indexed programs retain the exact complete genuine source execution; failed, absent and nonmatching selected calls are included. -/
theorem program_source (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : (Native (n := n) (source := source) (P := P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup ambient extractImpl)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile setup checks selectedAccept) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile
          (simulateQ (root setup checks) work))).run before := by
  have same : implementation setup ambient extractImpl ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile setup checks selectedAccept =
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl ∘ₛ
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile ∘ₛ root setup checks) := by
    funext query current
    exact query_source setup checks ambient extractImpl selectedAccept query current
  rw [← QueryImpl.simulateQ_compose, same, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]

/-- The complete genuinely routed client is exactly the original current-source first/capture/normalized-reveal/adaptive-post program, including its full Native/platform/pool/Book result. -/
theorem client_source (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : (Native (n := n) (source := source) (P := P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup ambient extractImpl)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile setup checks selectedAccept)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past first after))).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ambient extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile
          (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after))).run before := by
  rw [program_source]
  have erased := RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program_actual (E := E) setup checks created initial past first after
  change simulateQ (root setup checks) _ = _ at erased
  rw [erased]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal.client_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal
