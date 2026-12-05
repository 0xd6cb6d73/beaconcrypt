-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! Actual native lenses, private providers and root-cache sampling forward only ordinary coins. The chain-step certificate restricts the lineage interface to its actual known/step AST and never certifies its disclosure branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Every source ProbComp program enters the CellSpec only through ordinary coins. -/
theorem coins_quiet {A : Type} (work : ProbComp A) :
    (simulateQ coins work).AllQueriesSatisfy NonReveal := by
  apply quiet_simulate coins (fun _ => True) _ work (all_queries work)
  intro query _
  simp [coins, NonReveal]

/-- Native lens output retains the actual reached state and does not add a query. -/
theorem native_quiet {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (NativeH n source P) (OracleComp CellSpec) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal) (state : StateH n source P KemSK) :
    ((nativeWorkH work).run state).AllQueriesSatisfy NonReveal :=
  quiet_map _ _ (quiet state.1.1)

/-- World lens output retains the actual reached native fields without adding a query. -/
theorem world_quiet {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (WorldH n) (OracleComp CellSpec) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal) (state : StateH n source P KemSK) :
    ((worldWorkH work).run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro native
  exact quiet_map _ _ (quiet native.server.world.world)

/-- Every configured platform callback is a source ProbComp, not a cell disclosure callback. -/
theorem platform_quiet {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT P ProbComp A) (state : StateH n source P KemSK) :
    ((platformWorkH work).run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro native
  exact quiet_map _ _ (coins_quiet (work.run native.platform))

/-- The actual private KEM pool work enters through ordinary coins, including its reveal operation. -/
theorem provider_quiet {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (state : StateH n source P KemSK) :
    ((providerWorkH work).run state).AllQueriesSatisfy NonReveal :=
  quiet_map _ _ (coins_quiet (work.run state.1.2.1))

/-- Root cache hits and the selected ordinal are pure; fresh other roots use only source coins. -/
theorem root_quiet (index : Nat) (message : PqxdhCorrelatedExtractFamily.Message) (state : RootCacheH) :
    ((rootH index message).run state).AllQueriesSatisfy NonReveal := by
  simp only [rootH, StateT.run_mk]
  split
  · simp
  · split
    · simp
    · exact allQueriesSatisfy_bind (coins_quiet _) (fun _ => allQueriesSatisfy_pure _ _)

/-- The exact chain-step AST has only known/step queries, including literal chains. -/
theorem chain_quiet (chain : ChainH) : (chainStep chain).AllQueriesSatisfy NonReveal := by
  unfold chainStep
  apply quiet_map
  cases chain.2 <;>
    simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step, lineageCells, NonReveal, bind_pure_comp,
      OracleComp.isQueryBound_map_iff, AllQueriesSatisfy]

/-- Every private provider route is quiet; its source pool reveal is distinct from cell disclosure. -/
theorem kem_quiet {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((kemProviderH setup selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with query | query
  · exact provider_quiet _ state
  · rcases query with query | query
    · exact provider_quiet _ state
    · unfold kemProviderH
      split <;> exact provider_quiet _ state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.coins_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.coins_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.native_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.native_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.world_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.world_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.platform_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.platform_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.provider_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.provider_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.chain_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.chain_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.kem_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.kem_quiet
