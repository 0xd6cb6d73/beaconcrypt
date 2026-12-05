-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface
/-! The observed indexed program retains the real private pool and root Book through the existing generic KEM-first reassociation. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeKem
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The observed indexed client is an ordinary root-aware program, so generic KEM reassociation preserves the entire pool and Book. -/
theorem kem_first (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E)) (StateT Auxiliary ProbComp))
    (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : (Auxiliary × PqxdhLiveKemBirth.Pool KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ordinary extractImpl)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile (simulateQ (liveRoot setup checks) work))).run
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativeKemInterface.source setup.baseImpl setup.kem
            (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E)) ordinary)
          setup extractImpl) (simulateQ (liveRoot setup checks) work)).run before :=
  RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.program_source setup ordinary extractImpl _ before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeKem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeKem.kem_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeKem.kem_first
