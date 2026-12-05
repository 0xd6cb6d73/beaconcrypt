-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
/-! The consistent uniform-root experiment instantiates the executable changed-root source model exactly. Native/provider coins keep their original distribution and cache frame; the root reply and its persistent private cache are the only changed service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
open PqxdhKemIndCca PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootSpec RootOracle rootCoins)
open PqxdhCorrelatedExpandHybrid (uniformImpl)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK E P Value : Type} {base : OracleSpec I}

/-- Actual native/provider sampling forwards the same original coins and leaves the uniform-root cache untouched. -/
theorem coins (work : ProbComp Value) (cache : RootOracle.QueryCache) :
    (simulateQ uniformImpl (rootCoins work)).run cache = (fun value => (value, cache)) <$> work := by
  simp only [rootCoins, uniformImpl, QueryImpl.simulateQ_add_liftComp_left]
  have forward : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT RootOracle.QueryCache ProbComp) =
      (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget (StateT RootOracle.QueryCache ProbComp) := by
    congr 1
  rw [forward]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih => simp [← ih]

private theorem coins_apply (work : ProbComp Value) (cache : RootOracle.QueryCache) :
    simulateQ uniformImpl (rootCoins work) cache = (fun value => (value, cache)) <$> work := coins work cache

private theorem map_apply {A B : Type} (function : A → B) (work : StateT RootOracle.QueryCache ProbComp A)
    (cache : RootOracle.QueryCache) :
    (function <$> work) cache = Prod.map function id <$> work cache := StateT.run_map _ _ _

noncomputable def root (hmac : HmacSha512) : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec
    (StateT RootOracle.QueryCache ProbComp) := fun request =>
  simulateQ uniformImpl (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request.1 request.2)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret) (exposed : Bool)

/-- The actual root-valued source leaf under the consistent uniform interpreter is exactly the executable changed-root model, keeping the same native/provider state and cache jointly. -/
theorem query (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache) :
    (simulateQ uniformImpl ((RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed query).run before)).run cache =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (root setup.hmac) exposed query).run (before, cache) := by
  rcases before with ⟨native, early, past⟩
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | publicQuery)
  all_goals cases exposed
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update,
    RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
    root, StateT.run, simulateQ_map, Functor.map_map,
    Bool.false_eq_true, ite_false, ite_true]
  all_goals simp only [map_apply, coins_apply, Functor.map_map]
  all_goals rfl

/-- The entire adaptive Word/native program runs in the same changed-root source model under the actual consistent uniform-root interpreter. -/
theorem program (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache) :
    (simulateQ uniformImpl ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before)).run cache =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (root setup.hmac) exposed) work).run (before, cache) := by
  induction work using OracleComp.inductionOn generalizing before cache with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind selectedQuery next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query]
    simp only [bind_map_left, ih]
    rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.program

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
