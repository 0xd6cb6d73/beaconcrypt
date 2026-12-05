-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
/-! Root Book framing for existing ordinary KEM queries; no root or HMAC service is invoked. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed
variable {n : Nat} {I KemSK E S Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- Embedding any old KEM program retains its exact reply and old backend while leaving the persistent root Book unchanged. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S) (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation ordinary setup extractImpl)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work)).run (before, book) =
      (fun result => (result.1, (result.2, book))) <$> (simulateQ ordinary work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run]
    change ((fun result => (result.1, (result.2, book))) <$> (ordinary query).run before) >>= (fun result =>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation ordinary setup extractImpl)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed (next result.1))).run result.2) =
      (fun result => (result.1, (result.2, book))) <$> ((ordinary query).run before >>= fun result =>
        (simulateQ ordinary (next result.1)).run result.2)
    simp only [bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed.program
