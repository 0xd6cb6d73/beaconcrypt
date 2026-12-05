-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
/-! The actual source mode's pre-clear Word trace and correlated root-query log agree on every reached callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem map_apply {S A B : Type} (change : A → B) (work : StateT S (OracleComp PqxdhCorrelatedExpand.RootSpec) A) (before : S) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

/-- The actual mode callback's root-family chronology agrees exactly with its resulting private WordRead trace. -/
theorem query_log (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed query).run before)).run (labels before.2.2) =
      (fun result => (result, labels result.2.2.2)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed query).run before := by
  rcases query with ambientQuery | ((primitive | rootQuery) | publicQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument, StateT.run, simulateQ_map]
  all_goals rw [map_apply]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation]
    have logged := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log
      ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inl ambientQuery)).run before) (labels before.2.2)
    change (simulateQ handler (PqxdhCorrelatedExpand.rootCoins _) (labels before.2.2)) = _ at logged
    rw [logged]
    simp [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update,
      RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      PqxdhCorrelatedExpand.rootCoins, Functor.map_map]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation]
    have logged := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log
      ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inr primitive)).run before) (labels before.2.2)
    change (simulateQ handler (PqxdhCorrelatedExpand.rootCoins _) (labels before.2.2)) = _ at logged
    rw [logged]
    simp [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, Functor.map_map]
    rcases primitive with other | (kem | publicKeyQuery)
    · simp [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
        PqxdhCorrelatedExpand.rootCoins, Functor.map_map]
    · simp [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
        PqxdhCorrelatedExpand.rootCoins, Functor.map_map]
    · cases exposed <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, StateT.lift,
        PqxdhCorrelatedExpand.rootCoins, Functor.map_map]
  · rcases rootQuery with ⟨request, word⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, simulateQ_map]
    rw [map_apply]
    have logged := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.root_log setup.hmac request word (labels before.2.2)
    change (simulateQ handler (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root setup.hmac request word) (labels before.2.2)) = _ at logged
    rw [logged]
    simp [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, Functor.map_map,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.trace_log]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
    rfl
/-- The complete adaptive mode program keeps the root-query log equal to the pre-clear WordRead coordinate history. -/
theorem program_log (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before)).run (labels before.2.2) =
      (fun result => (result, labels result.2.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp [StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [query_log setup ambient selected pairs publicKey challenge exposed query before, bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

#guard_full_output_values query_log includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.root_log, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.trace_log, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log]
#guard_full_output_values program_log includes [query_log]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.query_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.query_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.program_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.program_log
