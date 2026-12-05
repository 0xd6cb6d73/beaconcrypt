-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer
/-! The executable word Server retains the actual native ambient and Current callbacks. Conversion, DH, state updates and retention use their original source interfaces; only private KEM shared replies and root request descriptors carry words. No whole-source correspondence is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev Ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E
abbrev Kernel := RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK
abbrev Source := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Spec := Ambient (n := n) (source := source) (E := E) +
  (Kernel (KemSK := KemSK) + RegistrationNativePlatformPublicAdapterArchivalRootServer.PublicHmacSpec)

def kernel : QueryImpl (Kernel (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.primitive query)))
  | .inl (.inr query) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr query))))
  | .inr query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inr query)))

def actualKernel : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK)
    (OracleComp (Source (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (Source (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.inl (.primitive query))))
  | .inl (.inr query) => (Source (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr query))
  | .inr request => (Source (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request))

def realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) : QueryImpl (Source (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT Word (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) := fun query marker => match query with
  | .inl (.inl query) => (fun reply => (reply, marker)) <$>
      (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)
  | .inl (.inr query) => simulateQ kernel
      ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize candidate (.inl (.inr query))).run marker)
  | .inr (.inl request) => simulateQ kernel
      ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize candidate (.inr request)).run marker)
  | .inr (.inr query) => (fun reply => (reply, marker)) <$>
      (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr query))

def get : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RegistrationNativeKemServerState.State n source) :=
  (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl .get))

def put (after : RegistrationNativeKemServerState.State n source) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Unit :=
  (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.put after)))

def modify (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Unit := do
  let before ← get
  put (change before)

def current (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Range query) :=
  (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr query))

noncomputable def agreementCore (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  kernel ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks

noncomputable def agreement (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun selected => do
  modify fun state => {state with server := {state.server with world :=
    {state.server.world with requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded selected.1}}}
  agreementCore checks selected

/-- Native primitive embedding and private word realization retain the complete original reply and marker. -/
theorem kernel_query (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain) (marker : Word) :
    (simulateQ (realize (n := n) (source := source) (E := E) candidate) (actualKernel query)).run marker =
      simulateQ kernel ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize candidate query).run marker) := by
  rcases query with (query | query) | request <;>
    simp only [actualKernel, simulateQ_spec_query, realize, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize, simulateQ_map, kernel]
  all_goals rfl

/-- The exact native embedding composes through arbitrary adaptive primitive programs without dropping state or private markers. -/
theorem kernel_program (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK) Value) (marker : Word) :
    (simulateQ (realize (n := n) (source := source) (E := E) candidate) (simulateQ actualKernel work)).run marker =
      simulateQ kernel ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize candidate) work).run marker) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (simulateQ_StateT_compose (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize candidate)
      (kernel (n := n) (source := source) (E := E) (KemSK := KemSK)) (realize candidate ∘ₛ actualKernel)
      (fun query state => (kernel_query (n := n) (source := source) (E := E) candidate query state).symm) work marker).symm

private theorem old_query (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain) :
    simulateQ (actualKernel (n := n) (source := source) (E := E))
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old query) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemServerInterface.lift query)) := by
  rcases query with query | (query | key) <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old,
    actualKernel, RegistrationNativeKemServerInterface.lift, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]

private theorem old_program (work : OracleComp (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK) Value) :
    simulateQ (actualKernel (n := n) (source := source) (E := E))
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (simulateQ RegistrationNativeKemServerInterface.lift work)) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, old_query, ih]

/-- Actual Server primitive embedding retains its exact complete native source program. -/
theorem actualCore_embedding (checks : PqxdhServerAuthExperiment.Checks) (query : RegistrationAgreementExecutor.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore (n := n) (source := source) (E := E) (KemSK := KemSK) checks query =
      simulateQ actualKernel (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks query) := by
  cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, old_program,
    RegistrationNativeKemServerInterface.primitive, simulateQ_spec_query, actualKernel]
  all_goals rfl

/-- The complete actual Server primitive callback retains native ambient state and realizes the same executable word routing. -/
theorem agreementCore_query (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word) :
    (simulateQ (realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore checks query)).run marker =
      simulateQ (agreementCore checks)
        ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate query).run marker) := by
  rw [actualCore_embedding, kernel_program, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_query]
  simp only [agreementCore, QueryImpl.simulateQ_compose]

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun reply => next reply.1 reply.2 := rfl

/-- Native state modification retains the actual full native state and leaves the private KEM word unchanged. -/
theorem modify_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) (marker : Word) :
    (simulateQ (realize (E := E) (KemSK := KemSK) candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemServerInterface.modify change)))).run marker =
      (fun reply => (reply, marker)) <$> modify change := by
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemServerInterface.put, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, bind_apply,
    StateT.run, realize, bind_map_left, modify, get, put, map_bind]
  rfl

/-- The actual request-history update precedes the same symbolic primitive, including root requests whose private bytes are never logged. -/
theorem agreement_query (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word) :
    (simulateQ (realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks query)).run marker =
      simulateQ (agreement checks)
        ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate query).run marker) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement, simulateQ_bind,
    StateT.run_bind, modify_realize, bind_map_left, agreementCore_query]
  cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize,
    StateT.run, simulateQ_map, simulateQ_spec_query, agreement, map_bind, RegistrationWorldAgreement.recorded]

/-- Every adaptive agreement continuation keeps the actual native request history and full callback replies. -/
theorem agreement_program (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) (marker : Word) :
    (simulateQ (realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks) work)).run marker =
      simulateQ (agreement checks)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) work).run marker) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (simulateQ_StateT_compose (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate)
      (agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks)
      (realize candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks)
      (fun query state => (agreement_query (n := n) (source := source) (E := E) candidate checks query state).symm) work marker).symm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualCore_embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.actualCore_embedding

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface
