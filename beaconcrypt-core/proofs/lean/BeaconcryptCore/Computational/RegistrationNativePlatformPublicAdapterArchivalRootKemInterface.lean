-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
/-! Honest root/HMAC instrumentation belongs to the pool-free ambient side of the ordinary KEM interface. Reassociation retains the complete actual private pool and persistent Book; no source or security equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev OldAmbient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E
abbrev RootPublic := RegistrationNativePlatformPublicAdapterArchivalRootService.Spec +
  RegistrationNativePlatformPublicAdapterArchivalRootServer.PublicHmacSpec
abbrev Ambient := OldAmbient (n := n) (source := source) (E := E) + RootPublic
abbrev Spec := RegistrationNativeKemInterface.Spec (Ambient (n := n) (source := source) (E := E)) KemSK
abbrev OldSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State

def compile : QueryImpl (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl query))
  | .inl (.inr query) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr query)
  | .inr query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr query))

def project (before : (Auxiliary × PqxdhLiveKemBirth.Pool KemSK) × Book) :
    (Auxiliary × Book) × PqxdhLiveKemBirth.Pool KemSK := ((before.1.1, before.2), before.1.2)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ordinary : QueryImpl (OldAmbient (n := n) (source := source) (E := E)) (StateT Auxiliary ProbComp))
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
  (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))

noncomputable def other : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Auxiliary × Book) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$> (ordinary query).run before.1
  | .inr (.inl request) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter setup.source setup.hmac extractImpl request).run before.2
  | .inr (.inr query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootService.publicHmac setup.hmac extractImpl query.1 query.2).run before.2

noncomputable def implementation := RegistrationNativeKemInterface.source setup.baseImpl setup.kem
  (Ambient (n := n) (source := source) (E := E)) (other setup ordinary extractImpl)

/-- Each reified current callback is an ordinary private KEM query or a pool-free ambient callback, with its complete original pool and Book. -/
theorem query_source (query : (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (Auxiliary × PqxdhLiveKemBirth.Pool KemSK) × Book) :
    (simulateQ (implementation setup ordinary extractImpl) (compile query)).run (project before) =
      Prod.map id project <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativeKemInterface.source setup.baseImpl setup.kem (OldAmbient (n := n) (source := source) (E := E)) ordinary)
          setup extractImpl query).run before := by
  rcases query with (query | (query | key)) | query
  · simp only [compile, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
      other, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run,
      project, Functor.map_map, Prod.map, id_eq]
  · cases query <;> simp only [compile, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run,
      PqxdhLiveKemBirth.poolImpl, project, Functor.map_map, Prod.map, id_eq, bind_pure_comp]
  · simp only [compile, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run,
      StateT.lift, project, Functor.map_map, Prod.map, id_eq, bind_pure_comp]
    rfl
  · cases query <;> simp only [compile, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
      other, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run,
      project, Functor.map_map, Prod.map, id_eq]

/-- Arbitrary adaptive current root/HMAC clients retain the full private pool, operational auxiliary state and persistent Book after ordinary-KEM reassociation. -/
theorem program_source (work : OracleComp (OldSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : (Auxiliary × PqxdhLiveKemBirth.Pool KemSK) × Book) :
    (simulateQ (implementation setup ordinary extractImpl) (simulateQ compile work)).run (project before) =
      Prod.map id project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativeKemInterface.source setup.baseImpl setup.kem (OldAmbient (n := n) (source := source) (E := E)) ordinary)
          setup extractImpl) work).run before := by
  rw [← QueryImpl.simulateQ_compose]
  exact (OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (fun query current => (query_source setup ordinary extractImpl query current).symm) work before).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.program_source
