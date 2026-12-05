-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider
/-! Native/Current composition is parametric in the private provider coordinates. Locally constructed primitive query coupling and exact native-Other embeddings suffice for full typed Accept; no whole-source or security correspondence is a field. This permits joint private root receipts without changing any native callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric
open PqxdhKemIndCca
variable {KemSK E P WPool APool Value : Type} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev Ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E
abbrev Native := RegistrationNativeKemServerState.State n source × P
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev State := Native (n := n) (source := source) (P := P) × WPool
abbrev ActualState := Native (n := n) (source := source) (P := P) × APool
def liftAmbient {Pool : Type}
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp)) :
    QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P) × Pool) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, before.2))) <$> (ambient query).run before.1

structure Services (candidate : MlKemSharedSecret)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp)) where
  project : WPool → APool
  actualKernel : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK)
    (StateT (ActualState (n := n) (source := source) (P := P) (APool := APool)) ProbComp)
  wordKernel : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
    (StateT (State (n := n) (source := source) (P := P) (WPool := WPool)) ProbComp)
  actual_other : ∀ query, actualKernel (.inl (.inl query)) = liftAmbient ambient (.inl (.primitive query))
  word_other : ∀ query, wordKernel (.inl (.inl query)) = liftAmbient ambient (.inl (.primitive query))
  coupled : ∀ checks, RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate
    (fun before => (before.1, project before.2))
    (actualKernel ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks)
    (wordKernel ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks)

def project {candidate : MlKemSharedSecret}
    {ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp)}
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (before : State (n := n) (source := source) (P := P) (WPool := WPool)) : ActualState (n := n) (source := source) (P := P) (APool := APool) :=
  (before.1, cfg.project before.2)

noncomputable def symbolic (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) : QueryImpl (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (WPool := WPool)) ProbComp)
  | .inl query => liftAmbient ambient query
  | .inr (.inl query) => cfg.wordKernel query
  | .inr (.inr query) => pure (hmac.eval query.1 query.2)

noncomputable def actual (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) : QueryImpl (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (ActualState (n := n) (source := source) (P := P) (APool := APool)) ProbComp)
  | .inl (.inl query) => liftAmbient ambient query
  | .inl (.inr query) => cfg.actualKernel (.inl (.inr query))
  | .inr (.inl request) => cfg.actualKernel (.inr request)
  | .inr (.inr query) => pure (hmac.eval query.1 query.2)

/-- Arbitrary actual native/Current continuations keep every platform effect and leave an arbitrary private provider coordinate untouched. -/
theorem ambient_run {Pool : Type}
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (work : OracleComp (Ambient (n := n) (source := source) (E := E)) Value)
    (before : Native (n := n) (source := source) (P := P)) (pool : Pool) :
    (simulateQ (liftAmbient ambient) work).run (before, pool) =
      (fun result => (result.1, (result.2, pool))) <$> (simulateQ ambient work).run before :=
  RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.ambient_run ambient work before pool

theorem actual_kernel (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain) :
    simulateQ (actual candidate hmac ambient cfg)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel query) =
      cfg.actualKernel query := by
  rcases query with (otherQuery | kemQuery) | request <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel, simulateQ_spec_query, actual, cfg.actual_other]

theorem symbolic_kernel (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    simulateQ (symbolic candidate hmac ambient cfg)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel query) =
      cfg.wordKernel query := by
  rcases query with (otherQuery | kemQuery) | request <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query, symbolic, cfg.word_other]

private theorem actual_kernel_program (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK) Value) :
    simulateQ (actual candidate hmac ambient cfg)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel work) =
      simulateQ (cfg.actualKernel) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, actual_kernel, ih]

private theorem symbolic_kernel_program (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value) :
    simulateQ (symbolic candidate hmac ambient cfg)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel work) =
      simulateQ (cfg.wordKernel) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, symbolic_kernel, ih]

private theorem actual_core (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    simulateQ (actual candidate hmac ambient cfg)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore checks query) =
      simulateQ (cfg.actualKernel)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks query) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualCore_embedding, actual_kernel_program]

private theorem symbolic_core (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    simulateQ (symbolic candidate hmac ambient cfg)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore checks query) =
      simulateQ (cfg.wordKernel)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.compose, symbolic_kernel_program]

def modifyProgram (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    OracleComp (Ambient (n := n) (source := source) (E := E)) Unit := do
  let before ← (Ambient (n := n) (source := source) (E := E)).query (.inl .get)
  (Ambient (n := n) (source := source) (E := E)).query (.inl (.put (change before)))

private theorem actual_modify (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    simulateQ (actual candidate hmac ambient cfg)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemServerInterface.modify change))) =
      simulateQ (liftAmbient ambient) (modifyProgram change) := by
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemServerInterface.put, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, simulateQ_bind, simulateQ_spec_query, actual, modifyProgram]
  rfl

private theorem symbolic_modify (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    simulateQ (symbolic candidate hmac ambient cfg)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change) =
      simulateQ (liftAmbient ambient) (modifyProgram change) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, symbolic, modifyProgram]
  rfl

private theorem recorded_eval (candidate : MlKemSharedSecret)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    RegistrationWorldAgreement.recorded (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery candidate query) =
      RegistrationWorldAgreement.recorded query.1 := by
  rcases query with ⟨query, word⟩
  cases query <;> rfl

theorem agreement_coupled (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate
      (project cfg)
      (actual candidate hmac ambient cfg ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks)
      (symbolic candidate hmac ambient cfg ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) := by
  intro query before
  rcases before with ⟨native, pool⟩
  simp only [project]
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, simulateQ_bind,
    actual_modify, symbolic_modify, StateT.run_bind, ambient_run, map_bind, bind_map_left, actual_core, symbolic_core,
    recorded_eval]
  apply bind_congr
  intro result
  simpa only [QueryImpl.compose, project, StateT.run] using
    cfg.coupled checks query (result.2, pool)

private theorem actual_get (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) :
    simulateQ (actual candidate hmac ambient cfg)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)) =
      liftAmbient ambient (.inl .get) := by
  simp only [RegistrationNativeKemServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, simulateQ_spec_query, actual]

private theorem symbolic_get (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) :
    simulateQ (symbolic candidate hmac ambient cfg)
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get = liftAmbient ambient (.inl .get) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, simulateQ_spec_query, symbolic]

private theorem bind_apply {U X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT U m X) (next : X → StateT U m Y) (before : U) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

theorem begin_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate
      (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run
          (project cfg before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.begin, simulateQ_bind, actual_get, symbolic_get,
    project, StateT.run, bind_apply, liftAmbient, map_bind, bind_map_left]
  apply bind_congr
  intro result
  rw [RegistrationReplaySchedule.begin_eq]
  split
  · rfl
  · simpa only [QueryImpl.simulateQ_compose, StateT.run,
      project] using
      RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server candidate _ _ _
        (agreement_coupled candidate hmac ambient cfg checks)
          result.1.server.control .Fresh authenticated (result.2, pool)

theorem current_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.current query)).run
          (project cfg before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, symbolic, actual, liftAmbient,
    StateT.run, project, Functor.map_map, Prod.map_def, id_eq]

private theorem finish_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord result)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.sourceFinish
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> result))).run
            (project cfg before) := by
  cases result with
  | fail error | div => rfl
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> try rfl
    rename_i accepted
    exact current_source candidate hmac ambient cfg (.retain accepted) before

theorem begin_retained_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.sourceFinish)).run
            (project cfg before) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [← begin_source candidate hmac ambient cfg checks authenticated before, bind_map_left]
  apply bind_congr
  rintro ⟨result, after⟩
  exact finish_source candidate hmac ambient cfg result after

theorem afterAuthentication_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run
          (project cfg before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication, simulateQ_bind, actual_get, symbolic_get,
    project, StateT.run, bind_apply, liftAmbient, map_bind, bind_map_left]
  apply bind_congr
  intro result
  split
  · rfl
  · simp only [simulateQ_bind, bind_apply, map_bind]
    have same := current_source candidate hmac ambient cfg .reserve (result.2, pool)
    simp only [StateT.run, project] at same
    rw [← same, bind_map_left]
    apply bind_congr
    rintro ⟨admitted, after⟩
    simp only [Prod.map_def, id_eq]
    split
    · exact begin_retained_source candidate hmac ambient cfg checks authenticated after
    · rfl

theorem afterPin_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run
          (project cfg before) := by
  cases pin with
  | fail error | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin, simulateQ_bind, StateT.run_bind, map_bind]
      rw [← current_source candidate hmac ambient cfg (.authenticate pin packet) before, bind_map_left]
      apply bind_congr
      rintro ⟨checked, after⟩
      simp only [Prod.map_def, id_eq]
      cases checked with
      | fail error | div => rfl
      | ok output =>
        rcases output with ⟨events, result⟩
        cases result <;> first | rfl | exact afterAuthentication_source candidate hmac ambient cfg checks _ after

theorem accept_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept checks packet)).run
          (project cfg before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.accept, simulateQ_bind, StateT.run_bind, map_bind]
  rw [← current_source candidate hmac ambient cfg .pin before, bind_map_left]
  apply bind_congr
  rintro ⟨pin, after⟩
  exact afterPin_source candidate hmac ambient cfg checks packet pin after

theorem typedAccept_source (candidate : MlKemSharedSecret) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (cfg : Services (KemSK := KemSK) (WPool := WPool) (APool := APool) candidate ambient) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (WPool := WPool)) :
    Prod.map id (project cfg) <$>
      (simulateQ (symbolic candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
      (simulateQ (actual candidate hmac ambient cfg)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (project cfg before) := by
  rcases before with ⟨native, pool⟩
  simp only [project]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept, simulateQ_bind, StateT.run_bind,
    actual_modify, symbolic_modify, ambient_run, map_bind, bind_map_left]
  apply bind_congr
  intro result
  simpa only [project] using
    accept_source candidate hmac ambient cfg checks packet (result.2, pool)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ambient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ambient_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.agreement_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.agreement_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.current_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.current_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.begin_retained_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.begin_retained_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.afterAuthentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.afterPin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.afterPin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.accept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.typedAccept_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric
