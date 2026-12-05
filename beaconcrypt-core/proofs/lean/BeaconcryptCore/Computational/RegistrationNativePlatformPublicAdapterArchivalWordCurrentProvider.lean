-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLoggedProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
/-! The complete native ambient and Current callbacks share the same external platform and remain separate from the private early KEM provider. This module joins those actual stateful callbacks to the locally proved evaluated-phase coupling. Root interpretation here is the real source comparison; the executable family reduction is separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider
open PqxdhKemIndCca
variable {I KemSK E P Value : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev Ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E
abbrev Native := RegistrationNativeKemServerState.State n source × P
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev State := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev ActualState := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

def other (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp)) :
    QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT (Native (n := n) (source := source) (P := P)) ProbComp) :=
  fun query => ambient (.inl (.primitive query))

def liftAmbient {Pool : Type} (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp)) :
    QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P) × Pool) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, before.2))) <$> (ambient query).run before.1

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) : QueryImpl (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl query => liftAmbient ambient query
  | .inr (.inl query) => RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup (other ambient)
      selected pairs publicKey challenge candidate query
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) : QueryImpl (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (ActualState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl (.inl query) => liftAmbient ambient query
  | .inl (.inr query) => RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup (other ambient)
      selected pairs publicKey challenge candidate (.inl (.inr query))
  | .inr (.inl request) => pure (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto request))
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

/-- Every adaptive native/Current continuation retains its full platform state and leaves the private provider coordinate untouched. -/
theorem ambient_run {Pool : Type}
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (work : OracleComp (Ambient (n := n) (source := source) (E := E)) Value)
    (before : Native (n := n) (source := source) (P := P)) (pool : Pool) :
    (simulateQ (liftAmbient ambient) work).run (before, pool) =
      (fun result => (result.1, (result.2, pool))) <$> (simulateQ ambient work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    change (((fun result => (result.1, (result.2, pool))) <$> (ambient query).run before) >>=
      fun result => (simulateQ (liftAmbient ambient) (next result.1)).run result.2) =
      (fun result => (result.1, (result.2, pool))) <$>
        ((ambient query).run before >>= fun result => (simulateQ ambient (next result.1)).run result.2)
    simp only [bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

/-- The actual native/Current service embeds the complete real primitive provider with unchanged typed replies and full state. -/
theorem actual_kernel (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain) :
    simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel query) =
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup (other ambient)
        selected pairs publicKey challenge candidate query := by
  rcases query with (otherQuery | kemQuery) | request <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel, simulateQ_spec_query, actual]
  all_goals rfl

/-- The same complete native/Current service embeds the opaque provider without exposing its selected candidate or private pool. -/
theorem symbolic_kernel (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel query) =
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup (other ambient)
        selected pairs publicKey challenge candidate query := by
  rcases query with (otherQuery | kemQuery) | request <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query, symbolic]
  all_goals rfl

private theorem actual_kernel_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK) Value) :
    simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualKernel work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup (other ambient)
        selected pairs publicKey challenge candidate) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, actual_kernel, ih]

private theorem symbolic_kernel_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value) :
    simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup (other ambient)
        selected pairs publicKey challenge candidate) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, symbolic_kernel, ih]

private theorem actual_core (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore checks query) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup (other ambient)
        selected pairs publicKey challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks query) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualCore_embedding, actual_kernel_program]

private theorem symbolic_core (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore checks query) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup (other ambient)
        selected pairs publicKey challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.compose, symbolic_kernel_program]

def modifyProgram (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    OracleComp (Ambient (n := n) (source := source) (E := E)) Unit := do
  let before ← (Ambient (n := n) (source := source) (E := E)).query (.inl .get)
  (Ambient (n := n) (source := source) (E := E)).query (.inl (.put (change before)))

private theorem actual_modify (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemServerInterface.modify change))) =
      simulateQ (liftAmbient ambient) (modifyProgram change) := by
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemServerInterface.put, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, simulateQ_bind, simulateQ_spec_query, actual, modifyProgram]
  rfl

private theorem symbolic_modify (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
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

/-- The actual higher native request-logging callbacks instantiate the concrete provider coupling on their full Current/platform state; no complete-source relation is supplied. -/
theorem agreement_coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate)
      (actual setup ambient selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks)
      (symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) := by
  intro query before
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project]
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, simulateQ_bind,
    actual_modify, symbolic_modify, StateT.run_bind, ambient_run, map_bind, bind_map_left, actual_core, symbolic_core,
    recorded_eval]
  apply bind_congr
  intro result
  simpa only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project, StateT.run] using
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_coupled setup (other ambient)
      selected pairs publicKey challenge candidate checks query (result.2, pool)

private theorem actual_get (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)) =
      liftAmbient ambient (.inl .get) := by
  simp only [RegistrationNativeKemServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, simulateQ_spec_query, actual]

private theorem symbolic_get (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get = liftAmbient ambient (.inl .get) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, simulateQ_spec_query, symbolic]

private theorem bind_apply {U X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT U m X) (next : X → StateT U m Y) (before : U) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

/-- Actual replay-controlled higher Server entry retains the same complete native/platform/provider poststate and evaluated agreement result. -/
theorem begin_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.begin, simulateQ_bind, actual_get, symbolic_get,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project, StateT.run, bind_apply, liftAmbient, map_bind, bind_map_left]
  apply bind_congr
  intro result
  rw [RegistrationReplaySchedule.begin_eq]
  split
  · rfl
  · simpa only [QueryImpl.simulateQ_compose, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project] using
      RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server candidate _ _ _
        (agreement_coupled setup ambient selected pairs publicKey challenge candidate checks)
          result.1.server.control .Fresh authenticated (result.2, pool)

/-- Every actual Current callback retains the same complete native/platform result and does not alter the private provider coordinate. -/
theorem current_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.current query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, symbolic, actual, liftAmbient,
    StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project, Functor.map_map, Prod.map_def, id_eq]

private theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord result)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.sourceFinish
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> result))).run
            (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  cases result with
  | fail error | div => rfl
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> try rfl
    rename_i accepted
    exact current_source setup ambient selected pairs publicKey challenge candidate (.retain accepted) before

/-- Actual one-use retention follows the same complete replay-controlled operational agreement and keeps the exact native/platform/provider state. -/
theorem begin_retained_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.sourceFinish)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [← begin_source setup ambient selected pairs publicKey challenge candidate checks authenticated before, bind_map_left]
  apply bind_congr
  rintro ⟨result, after⟩
  exact finish_source setup ambient selected pairs publicKey challenge candidate result after

/-- Actual replay membership and stateful Current.reserve/retain remain in the concrete early-provider execution with the same complete native/platform/token state. -/
theorem afterAuthentication_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (authenticated : registration.AuthenticatedInit) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication, simulateQ_bind, actual_get, symbolic_get,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project, StateT.run, bind_apply, liftAmbient, map_bind, bind_map_left]
  apply bind_congr
  intro result
  split
  · rfl
  · simp only [simulateQ_bind, bind_apply, map_bind]
    have same := current_source setup ambient selected pairs publicKey challenge candidate .reserve (result.2, pool)
    simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project] at same
    rw [← same, bind_map_left]
    apply bind_congr
    rintro ⟨admitted, after⟩
    simp only [Prod.map_def, id_eq]
    split
    · exact begin_retained_source setup ambient selected pairs publicKey challenge candidate checks authenticated after
    · rfl

/-- Actual pin validation and mandatory authentication events feed the same concrete retained-token execution, with complete source/platform/provider poststate. -/
theorem afterPin_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  cases pin with
  | fail error | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin, simulateQ_bind, StateT.run_bind, map_bind]
      rw [← current_source setup ambient selected pairs publicKey challenge candidate (.authenticate pin packet) before, bind_map_left]
      apply bind_congr
      rintro ⟨checked, after⟩
      simp only [Prod.map_def, id_eq]
      cases checked with
      | fail error | div => rfl
      | ok output =>
        rcases output with ⟨events, result⟩
        cases result <;> first | rfl | exact afterAuthentication_source setup ambient selected pairs publicKey challenge candidate checks _ after

/-- Complete actual Accept retains the same pin/auth/replay/reserve/one-use token and entire concrete early-provider execution state. -/
theorem accept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.accept, simulateQ_bind, StateT.run_bind, map_bind]
  rw [← current_source setup ambient selected pairs publicKey challenge candidate .pin before, bind_map_left]
  apply bind_congr
  rintro ⟨pin, after⟩
  exact afterPin_source setup ambient selected pairs publicKey challenge candidate checks packet pin after

/-- Complete actual typed Accept, including its parsed-attempt counter, is the evaluated word/provider execution with the same native/platform/token state and full private KEM transcript. -/
theorem typedAccept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
      (simulateQ (actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  rcases before with ⟨native, pool⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept, simulateQ_bind, StateT.run_bind,
    actual_modify, symbolic_modify, ambient_run, map_bind, bind_map_left]
  apply bind_congr
  intro result
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project] using
    accept_source setup ambient selected pairs publicKey challenge candidate checks packet (result.2, pool)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.ambient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.ambient_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.symbolic_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.symbolic_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.agreement_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.agreement_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.current_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.current_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.begin_retained_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.begin_retained_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.afterAuthentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.afterPin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.afterPin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.accept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.typedAccept_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider
