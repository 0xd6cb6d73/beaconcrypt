-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
import BeaconcryptCore.Computational.RegistrationNativeKemWorldUniform
/-! State normalizations that commute with whole stateful executions, for the Accept case of the later-disclosure entry coupling.

A normalization `f` of a state commutes with a stateful computation when running from a state and then normalizing has the same distribution as running from the normalized state and then normalizing (`Commutes`). Pure steps (for idempotent `f`), binds and whole oracle simulations whose every query commutes inherit the property (`commutes_pure`, `commutes_bind`, `commutes_map`, `commutes_simulateQ`).

Two instances are proved on the actual source definitions. First, the private Word root history of the Codex changed-root model (`ArchivalWordRootModel.service`, for every ambient service, root interpreter and mode) is write-only: erasing it before or after any query gives the same normalized result (`service_commutes`, `program_commutes`). Second, the record World's private uniform-draw counter is never read: the World hash effect (`hash_commutes`) and therefore the actual Init authentication `RegistrationWorldAuthentication.begin` (`begin_commutes`) commute with the uniform-accounting mask `RegistrationNativeKemWorldUniform.mask`, by the counted-sampler lemma `sampled_mask`. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)

/-- A state normalization commutes with a stateful computation. -/
def Commutes {σ α : Type} (f : σ → σ) (work : StateT σ ProbComp α) : Prop :=
  ∀ before, Prod.map id f <$> work.run before = Prod.map id f <$> work.run (f before)

theorem commutes_pure {σ α : Type} (f : σ → σ) (idem : ∀ state, f (f state) = f state) (value : α) :
    Commutes f (pure value : StateT σ ProbComp α) := by
  intro before
  simp only [StateT.run_pure, map_pure, Prod.map, id_eq, idem]

theorem commutes_bind {σ α β : Type} (f : σ → σ) (work : StateT σ ProbComp α) (next : α → StateT σ ProbComp β)
    (first : Commutes f work) (rest : ∀ value, Commutes f (next value)) : Commutes f (work >>= next) := by
  intro before
  have step : ∀ start, Prod.map id f <$> (work >>= next).run start =
      (Prod.map id f <$> work.run start) >>= fun result => Prod.map id f <$> (next result.1).run result.2 := by
    intro start
    simp only [StateT.run_bind, map_bind, bind_map_left, Prod.map, id_eq]
    exact bind_congr fun result => rest result.1 result.2
  rw [step, step, first before]

theorem commutes_map {σ α β : Type} (f : σ → σ) (function : α → β) (work : StateT σ ProbComp α)
    (first : Commutes f work) : Commutes f (function <$> work) := by
  intro before
  have mapped := congrArg (fun run => Prod.map function id <$> run) (first before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using mapped

theorem commutes_simulateQ {σ α ι : Type} {spec : OracleSpec ι} (f : σ → σ) (idem : ∀ state, f (f state) = f state)
    (impl : QueryImpl spec (StateT σ ProbComp)) (step : ∀ query, Commutes f (impl query))
    (work : OracleComp spec α) : Commutes f (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using commutes_pure f idem value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact commutes_bind f _ _ (step query) ih

/-! ### The Word root history is write-only -/

section History
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK E P Cache : Type} {base : OracleSpec I}

/-- Erase the private Word root history of a changed-root model state. -/
def erase (state : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P)
    (KemSK := KemSK) (Cache := Cache)) :
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P)
      (KemSK := KemSK) (Cache := Cache) :=
  ((state.1.1, (state.1.2.1, [])), state.2)

theorem erase_idem (state : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P)
    (KemSK := KemSK) (Cache := Cache)) : erase (erase state) = erase state := rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret)
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))

/-- Every query of the changed-root model commutes with erasing the private Word root history. -/
theorem service_commutes (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    Commutes erase (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey
      challenge candidate root exposed query) := by
  intro before
  rcases before with ⟨⟨native, provider, history⟩, cache⟩
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  all_goals try cases exposed
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    Bool.false_eq_true, ite_false, ite_true, StateT.run, StateT.lift, erase, Functor.map_map,
    bind_pure_comp, Prod.map, id_eq]
  all_goals rfl

/-- Whole programs of the changed-root model commute with erasing the private Word root history. -/
theorem program_commutes {α : Type} (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) α) :
    Commutes erase (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey
      challenge candidate root exposed) work) :=
  commutes_simulateQ erase erase_idem _ (service_commutes setup ambient selected pairs publicKey challenge candidate root exposed) work

end History

/-! ### The World uniform-draw counter is never read -/

section World
variable {n : Nat} {ι KemSK Reader Response : Type} {baseSpec : OracleSpec ι}
open RegistrationNativeKemWorldUniform (mask)

/-- The World hash effect commutes with the uniform-accounting mask. -/
theorem hash_commutes (bytes : Pqxdh.Bytes) :
    Commutes mask (PqxdhRecordLiftWorld.effects (n := n) (.inr (.hash bytes))) := by
  have shape : ∀ state : PqxdhRecordLiftWorld.State n,
      Prod.map id mask <$> (PqxdhRecordLiftWorld.effects (n := n) (.inr (.hash bytes))).run state =
        (fun value => (value.1, mask { PqxdhRecordLiftWorld.chargeEffect (.inr (.hash bytes)) state with primitive :=
          ((PqxdhRecordLiftWorld.chargeEffect (.inr (.hash bytes)) state).primitive.1, value.2) })) <$>
          (CtxRomAuth.ctxRandomOracle ((), bytes)).run state.primitive.2 := by
    intro state
    have sampled := RegistrationNativeKemWorldUniform.sampled_mask
      ((CtxRomAuth.ctxRandomOracle ((), bytes)).run state.primitive.2) (PqxdhRecordLiftWorld.chargeEffect (.inr (.hash bytes)) state)
    have mapped := congrArg (fun work => (fun result => (result.1.1, mask { result.2 with primitive :=
      (result.2.primitive.1, result.1.2) })) <$> work) sampled
    simp only [Functor.map_map, Prod.map, id_eq] at mapped
    simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run, bind_pure_comp, Functor.map_map,
      Prod.map, id_eq]
    exact mapped
  intro before
  rw [shape, shape]
  rfl

/-- The actual World Init authentication commutes with the uniform-accounting mask. -/
theorem begin_commutes (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Commutes mask (RegistrationWorldAuthentication.begin (n := n) setup codec route verify pin packet) := by
  have composed : RegistrationWorldAuthentication.begin (n := n) setup codec route verify pin packet =
      simulateQ (RegistrationWorldAuthentication.implementation setup codec route verify)
        (RegistrationAuthenticationExecutor.begin pin packet) := by
    unfold RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program
      RegistrationWorldAuthentication.implementation
    rw [QueryImpl.simulateQ_compose]
  rw [composed]
  apply commutes_simulateQ mask RegistrationNativeKemWorldUniform.mask_idempotent
  intro query
  cases query with
  | hash request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      PqxdhRecordLiftWorld.handler]
    exact commutes_bind mask _ _ (hash_commutes _)
      (fun _ => commutes_pure mask RegistrationNativeKemWorldUniform.mask_idempotent _)
  | mldsa request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, simulateQ_pure]
    exact commutes_pure mask RegistrationNativeKemWorldUniform.mask_idempotent _
  | ed25519 request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, simulateQ_pure]
    exact commutes_pure mask RegistrationNativeKemWorldUniform.mask_idempotent _

end World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.Commutes' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.Commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_pure' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_simulateQ' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.commutes_simulateQ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.erase_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.erase_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.service_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.service_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.program_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.program_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.hash_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.hash_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.begin_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.begin_commutes

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute
