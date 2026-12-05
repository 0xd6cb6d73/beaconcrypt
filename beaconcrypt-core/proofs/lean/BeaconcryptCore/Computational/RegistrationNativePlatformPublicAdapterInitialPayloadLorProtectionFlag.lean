-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend
import BeaconcryptCore.Computational.RegistrationNativeSelectiveHiddenDemand
import BeaconcryptCore.Computational.RegistrationNativeInstallKernelStorage
/-! A private success flag beside the challenge-slot tracker of the tracked native model.

The tracked native model of `LorTrackedFrontend.native` records, while a challenge callback is marked active, the slot of every masked hidden demand reply. This module adds one more private bit next to that tracker: the flag becomes true exactly when an eager material demand returns a reply (`some`) while the tracker is active. The flagged dictionary, evaluator, frontend Build, typed callbacks and marked handler are copies of the tracked ones in which only this bit is added; erasing it gives back exactly the tracked definitions (`dictionary_erases`, `evaluateNative_erases`, `frontend_erases`, `typed_erases`, `native_erases`, `program_erases`).

The main facts are about one challenge Build. `demand_hidden`: if a demanded message satisfies `InstallKernelStorage.Selected` and the actual eager demand returns a choice, that choice is a hidden reference (the selective hidden service sends only realized selected inputs to the hidden branch, and `SelectiveHiddenDemand.successful` shows that a successful hidden branch returns a hidden reference). `dictionary_program`: when every demand of a free Server compiler program is selected and the tracker is active, the invariant `Raised` (flag set implies a selected slot) is preserved; `frontend_raised` lifts this to the tracked native frontend Build under exactly the `AllQueriesSatisfy` premise that the protection trace (R1) proves for frozen eligible challenge Builds. `dictionary_inactive_program`, `frontend_inactive` and `typed_inactive` show that an inactive tracker and its flag are left unchanged by every callback, and `typed_build` states `frontend_raised` for the flagged typed Build callback. There is no probability, secrecy or success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker capture)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)

/-- A stateless simulation only shrinks the support. -/
private theorem simulate_support {ι₁ ι₂ α : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl spec₁ (OracleComp spec₂)) (work : OracleComp spec₁ α) :
    support (simulateQ impl work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, support_pure, subset_refl]
  | query_bind query next ih =>
      intro result supported
      simp only [simulateQ_query_bind, mem_support_bind_iff] at supported
      obtain ⟨reply, _, member⟩ := supported
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply member⟩

section Demand
variable {n : Nat}

/-- A selected message never gets a successful known choice from the selective hidden service. -/
private theorem selected_hidden (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : RegistrationNativeRelatedFamily.Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (message : RegistrationNativeRelatedFamily.Message)
    (selected : ∀ bytes, input message = some bytes → RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true)
    (before after : RegistrationNativeSelectiveHiddenService.State n) (choice : RegistrationNativePairedChoice.Choice n)
    (supported : (some choice, after) ∈ support
      ((RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run before)) :
    ∃ reference, choice = .hidden reference := by
  cases realized : input message with
  | none =>
    by_cases prepared : before.1.prepared message = true
    · simp only [RegistrationNativeSelectiveHiddenService.demand, StateT.run, prepared, ite_true, realized,
        RegistrationNativeSelectiveHiddenService.onHidden, RegistrationNativeHiddenService.demand, map_pure,
        mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at supported
    · simp only [RegistrationNativeSelectiveHiddenService.demand, StateT.run, prepared, Bool.false_eq_true, ite_false,
        RegistrationNativeSelectiveHiddenService.onHidden, RegistrationNativeHiddenService.demand, map_pure,
        mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at supported
  | some bytes =>
    obtain ⟨reference, same, _, _⟩ := RegistrationNativeSelectiveHiddenDemand.successful source input inside candidate message bytes
      before after choice realized (selected bytes realized) supported
    exact ⟨reference, same⟩

variable {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)

/-- A successful actual eager material demand of a selected message returns a hidden reference. -/
theorem demand_hidden (message : RegistrationNativeRelatedFamily.Message)
    (selected : RegistrationNativeInstallKernelStorage.Selected setup seed scalar candidate message)
    (before after : View n KemSK ProviderState) (choice : RegistrationNativePairedChoice.Choice n)
    (supported : (some choice, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup codec route wire sign seed scalar candidate
        provider message).run before)) :
    ∃ reference, choice = .hidden reference := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand, StateT.run, Functor.map_map,
    support_map, Set.mem_image] at supported
  obtain ⟨outer, reached, same⟩ := supported
  have chosen : outer.1.1 = some choice := congrArg Prod.fst same
  have inner : outer.1 ∈ support ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider
      (.inl (.inr (.inl (.inl message))))).run (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.restore before).1) :=
    support_simulateQ_run'_subset (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route) _ _ (by
      rw [StateT.run'_eq, support_map]
      exact Set.mem_image_of_mem Prod.fst reached)
  rw [RegistrationNativeSelectiveHiddenInterpreter.query_demand] at inner
  simp only [RegistrationNativeSelectiveHiddenInterpreter.onKeys, StateT.run, support_map, Set.mem_image] at inner
  obtain ⟨service, serviceReached, serviceSame⟩ := inner
  have serviceChosen : service.1 = some choice := (congrArg Prod.fst serviceSame).trans chosen
  have member := simulate_support _ _ serviceReached
  rw [show service = (some choice, service.2) from Prod.ext serviceChosen rfl] at member
  exact selected_hidden setup.source (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
    (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate message
    selected _ _ choice member

end Demand

section Dictionary
variable {n : Nat} {ι KemSK ProviderState Reader Response P : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)

/-- The private ghost: the challenge-slot tracker and the success flag. -/
abbrev Ghost (n : Nat) := Tracker n × Bool

/-- Whether one Server dictionary reply raises the flag: a material demand answered (`some`) while the tracker is active. -/
def raised (tracker : Tracker n) : (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain) →
    (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range query → Bool
  | .inl _, reply => tracker.active && Option.isSome reply
  | .inr _, _ => false

/-- The flag invariant: a raised flag implies a selected slot. -/
def Raised (ghost : Ghost n) : Prop := ghost.2 = true → ghost.1.selected ≠ none

/-- The Server dictionary query predicate of the protection trace: every material demand is selected. -/
def Protected : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain → Prop
  | .inl message => RegistrationNativeInstallKernelStorage.Selected setup seed scalar candidate message
  | .inr _ => True

/-- The flagged native material/effect dictionary: the tracked dictionary, and the flag raised by an answered active demand. -/
noncomputable def dictionary : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n)
    (StateT (View n KemSK ProviderState × Ghost n) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2.1, (result.2.2, before.2.2 || raised before.2.1 query result.1)))) <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary setup codec route wire sign seed scalar candidate provider
      query).run (before.1, before.2.1)

/-- Evaluation of a native source compiler program under the flagged dictionary, threading platform state and private stop as the tracked evaluator. -/
noncomputable def evaluateNative {X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X) :
    StateT (NativeState n KemSK ProviderState P × Ghost n) ProbComp X := fun before =>
  (fun result => (result.1.1, (((result.1.2, before.1.1.2), result.2.1), result.2.2))) <$>
    (simulateQ (dictionary setup codec route wire sign seed scalar candidate provider) (work.run before.1.1.1)).run (before.1.2, before.2)

/-- Erasing the flag from a flagged dictionary leaf gives the tracked dictionary leaf. -/
theorem dictionary_erases (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : View n KemSK ProviderState × Ghost n) :
    Prod.map id (fun state => (state.1, state.2.1)) <$> (dictionary setup codec route wire sign seed scalar candidate provider query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary setup codec route wire sign seed scalar candidate provider
        query).run (before.1, before.2.1) := by
  simp only [dictionary, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']

/-- Erasing the flag from the flagged evaluator gives the tracked evaluator for every source compiler program. -/
theorem evaluateNative_erases {X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X)
    (before : NativeState n KemSK ProviderState P × Ghost n) :
    Prod.map id (fun state => (state.1, state.2.1)) <$>
      (evaluateNative setup codec route wire sign seed scalar candidate provider work).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative setup codec route wire sign seed scalar candidate
        provider work).run (before.1, before.2.1) := by
  have erased := map_run_simulateQ_eq_of_query_map_eq
    (dictionary setup codec route wire sign seed scalar candidate provider)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary setup codec route wire sign seed scalar candidate provider)
    (fun state => (state.1, state.2.1)) (dictionary_erases setup codec route wire sign seed scalar candidate provider)
    (work.run before.1.1.1) (before.1.2, before.2)
  dsimp only [StateT.run] at erased
  simp only [evaluateNative, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.evaluateNative, StateT.run]
  rw [← erased]
  simp only [Functor.map_map]
  rfl

/-- A demand without reply leaves the tracker unchanged. -/
private theorem capture_none (before : Tracker n) : capture none before = before := by
  unfold capture
  split
  · rfl
  · split <;> rfl

/-- One flagged dictionary leaf at a protected query, with an active tracker, keeps the tracker active and preserves `Raised`. -/
theorem dictionary_step (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (protectedQuery : Protected setup seed scalar candidate query)
    (before : View n KemSK ProviderState × Ghost n) (active : before.2.1.active = true) (raisedBefore : Raised before.2)
    (result : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range query × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((dictionary setup codec route wire sign seed scalar candidate provider query).run before)) :
    result.2.2.1.active = true ∧ Raised result.2.2 := by
  rcases query with message | effect
  · simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨⟨reply, after⟩, reached, rfl⟩ := supported
    refine ⟨(RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_active _ _).trans active, ?_⟩
    intro flagged
    cases reply with
    | none =>
      simp only [raised, Option.isSome_none, Bool.and_false, Bool.or_false] at flagged
      simp only [Option.map_none, capture_none]
      exact raisedBefore flagged
    | some choice =>
      obtain ⟨reference, rfl⟩ := demand_hidden setup codec route wire sign seed scalar candidate provider message protectedQuery
        before.1 after choice reached
      have masked : Option.map RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask
          (some (RegistrationNativePairedChoice.Choice.hidden reference)) =
          some (.hidden ⟨reference.slot, reference.material.2⟩) := rfl
      simp only [masked]
      cases chosen : before.2.1.selected with
      | none =>
        rw [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_hidden _ _ active chosen]
        exact Option.some_ne_none _
      | some slot =>
        rw [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_retains _ _ slot chosen]
        exact Option.some_ne_none _
  · simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    refine ⟨active, ?_⟩
    intro flagged
    simp only [raised, Bool.or_false] at flagged
    exact raisedBefore flagged

/-- Every free Server compiler program whose material demands are all selected, run under the flagged dictionary with an active tracker, preserves `Raised` and the active tracker. -/
theorem dictionary_program {X : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X)
    (protectedWork : work.AllQueriesSatisfy (Protected setup seed scalar candidate))
    (before : View n KemSK ProviderState × Ghost n) (active : before.2.1.active = true) (raisedBefore : Raised before.2)
    (result : X × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((simulateQ (dictionary setup codec route wire sign seed scalar candidate provider) work).run before)) :
    result.2.2.1.active = true ∧ Raised result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact ⟨active, raisedBefore⟩
  | query_bind query next ih =>
    obtain ⟨protectedQuery, protectedNext⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp protectedWork
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨step, reached, continued⟩ := supported
    obtain ⟨stepActive, stepRaised⟩ := dictionary_step setup codec route wire sign seed scalar candidate provider query protectedQuery
      before active raisedBefore step reached
    exact ih step.1 (protectedNext step.1) step.2 stepActive stepRaised continued

/-- An inactive tracker and its flag are unchanged by every flagged dictionary leaf. -/
theorem dictionary_inactive (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : View n KemSK ProviderState × Ghost n) (inactive : before.2.1.active = false)
    (result : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range query × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((dictionary setup codec route wire sign seed scalar candidate provider query).run before)) :
    result.2.2 = before.2 := by
  rcases query with message | effect
  · simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_inactive _ _ inactive, raised, inactive,
      Bool.false_and, Bool.or_false]
  · simp only [dictionary, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    simp only [raised, Bool.or_false]

/-- An inactive tracker and its flag are unchanged by every free Server compiler program under the flagged dictionary. -/
theorem dictionary_inactive_program {X : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X)
    (before : View n KemSK ProviderState × Ghost n) (inactive : before.2.1.active = false)
    (result : X × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((simulateQ (dictionary setup codec route wire sign seed scalar candidate provider) work).run before)) :
    result.2.2 = before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨step, reached, continued⟩ := supported
    have kept := dictionary_inactive setup codec route wire sign seed scalar candidate provider query before inactive step reached
    rw [ih step.1 step.2 (by rw [kept]; exact inactive) continued, kept]

end Dictionary

section Build
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)

/-- Frontend state of the flagged native Build: frontend platform state and private stop, native view and ghost. -/
abbrev FrontendState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × (View n KemSK ProviderState × Ghost n)

omit primitive in
/-- Install the Server/control and receipts produced by a flagged native Build, keeping the native view and the ghost. -/
def install {mldsa : RegistrationNativeMldsa.Source} (before : RegistrationNativePublicFrontend.State mldsa)
    (result : (RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State) ×
      (NativeState n KemSK ProviderState P × Ghost n)) :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ((({ before with server := result.1.2, environment := { before.environment with receipts := result.2.1.1.1.1, recordRequests := [] } },
      result.2.1.1.1.2), result.2.1.1.2), (result.2.1.2, result.2.2)))

/-- The flagged native frontend Build: the native source Build compiler under the flagged dictionary, installed into the frontend state. -/
noncomputable def frontend (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8)) :
    StateT (FrontendState n KemSK ProviderState P mldsa) ProbComp (RustM (Option (U64 × Pqxdh.Bytes))) := fun before =>
  install before.1.1.1 <$>
    (evaluateNative setup codec route wire sign seed scalar candidate provider
      (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
        ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server))).run
      ((((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2.1), before.2.2)

/-- Erasing the flag from the flagged native frontend Build gives the tracked native frontend Build. -/
theorem frontend_erases (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8))
    (before : FrontendState n KemSK ProviderState P mldsa) :
    Prod.map id (fun state => (state.1, (state.2.1, state.2.2.1))) <$>
      (frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle
        application).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve mldsa handle application).run (before.1, (before.2.1, before.2.2.1)) := by
  have erased := evaluateNative_erases setup codec route wire sign seed scalar candidate provider
    (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server))
    ((((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2.1), before.2.2)
  dsimp only [StateT.run] at erased
  simp only [frontend, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend, StateT.run]
  rw [← erased]
  simp only [Functor.map_map]
  rfl

/-- The flagged native frontend Build from an inactive tracker leaves the tracker and the flag unchanged. -/
theorem frontend_inactive (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8))
    (before : FrontendState n KemSK ProviderState P mldsa) (inactive : before.2.2.1.active = false)
    (result : RustM (Option (U64 × Pqxdh.Bytes)) × FrontendState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper
      writer reserve mldsa handle application).run before)) :
    result.2.2.2 = before.2.2 := by
  simp only [frontend, evaluateNative, StateT.run, Functor.map_map, support_map, Set.mem_image] at supported
  obtain ⟨evaluated, reached, rfl⟩ := supported
  exact dictionary_inactive_program setup codec route wire sign seed scalar candidate provider _ _ inactive evaluated reached

/-- A frozen eligible challenge Build: when every material demand of the compiled SDK Build program at the current Server state is selected (for every platform frame), the flagged native frontend Build from an active tracker keeps it active and preserves `Raised`. -/
theorem frontend_raised (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8))
    (before : FrontendState n KemSK ProviderState P mldsa) (active : before.2.2.1.active = true) (raisedBefore : Raised before.2.2)
    (protectedBuild : ∀ frame : PublicState P,
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source keyView failure allocation erased helper sign
        writer reserve) ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)).run frame).AllQueriesSatisfy
        (Protected setup seed scalar candidate))
    (result : RustM (Option (U64 × Pqxdh.Bytes)) × FrontendState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper
      writer reserve mldsa handle application).run before)) :
    result.2.2.2.1.active = true ∧ Raised result.2.2.2 := by
  simp only [frontend, evaluateNative, StateT.run, Functor.map_map, support_map, Set.mem_image] at supported
  obtain ⟨evaluated, reached, rfl⟩ := supported
  exact dictionary_program setup codec route wire sign seed scalar candidate provider _ (protectedBuild _) _ active raisedBefore evaluated reached

end Build

section Typed
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- State of the flagged native run: the native frontend state of the warm source chain and the ghost. -/
abbrev FlagState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × Ghost n

/-- The flagged native typed callbacks: the typed Build is the flagged native frontend Build, every other callback is the untracked native callback with the ghost kept (as `LorTrackedFrontend.typed`). -/
noncomputable def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (FlagState n KemSK ProviderState P mldsa) ProbComp)
  | .inr (.build handle application) => fun before =>
      (fun result => (result.1, ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal result.2.1, result.2.2.1),
        result.2.2.2))) <$>
        (frontend setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reservePeer mldsa
          handle application).run (before.1.1, (before.1.2, before.2))
  | query => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider
        (default : CtxRomAuth.CtxKey) checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer query).run before.1

/-- The flagged native marked handler: typed callbacks as in `typed`, a private marker only sets the activity flag of the tracker. -/
noncomputable def native : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed
    (StateT (FlagState n KemSK ProviderState P mldsa) ProbComp)
  | .inl query => typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query
  | .inr marker => fun before => pure ((), (before.1, ({ before.2.1 with active := marker }, before.2.2)))

/-- Erasing the flag from a flagged native typed callback gives the tracked native typed callback. -/
theorem typed_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : FlagState n KemSK ProviderState P mldsa) :
    Prod.map id (fun state => (state.1, state.2.1)) <$>
      (typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed setup codec route wire sign seed scalar candidate provider
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer query).run (before.1, before.2.1) := by
  have other : ∀ (work : StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa)
      ProbComp (RegistrationNativeRawAdapter.TypedSpec.Range query)),
      Prod.map id (fun state => (state.1, state.2.1)) <$> (fun result => (result.1, (result.2, before.2))) <$> work.run before.1 =
        (fun result => (result.1, (result.2, before.2.1))) <$> work.run before.1 := by
    intro work
    simp only [Functor.map_map, Prod.map, id_eq]
  cases query with
  | inl coin => exact other _
  | inr command => cases command with
    | build handle application =>
      have built := congrArg (Functor.map (fun result : RustM (Option (U64 × Pqxdh.Bytes)) ×
          RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.FrontendState n KemSK ProviderState P mldsa =>
            (result.1, ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal result.2.1, result.2.2.1),
              result.2.2.2))))
        (frontend_erases setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reservePeer
          mldsa handle application (before.1.1, (before.1.2, before.2)))
      simp only [Functor.map_map] at built
      simp only [typed, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed, StateT.run, Functor.map_map]
      exact built
    | _ => exact other _

/-- Erasing the flag from every flagged native marked callback gives the tracked native marked callback. -/
theorem native_erases (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : FlagState n KemSK ProviderState P mldsa) :
    Prod.map id (fun state => (state.1, state.2.1)) <$>
      (native setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native setup codec route wire sign seed scalar candidate provider
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer query).run (before.1, before.2.1) := by
  cases query with
  | inl query =>
    exact typed_erases setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before
  | inr marker =>
    simp only [native, RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native, StateT.run, map_pure,
      Prod.map, id_eq]

/-- Erasing the flag from a whole flagged marked typed run gives the tracked native run. -/
theorem program_erases {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed X)
    (before : FlagState n KemSK ProviderState P mldsa) :
    Prod.map id (fun state => (state.1, state.2.1)) <$>
      (simulateQ (native setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native setup codec route wire sign seed scalar
        candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer) work).run (before.1, before.2.1) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (fun state => (state.1, state.2.1))
    (native_erases setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work before

/-- Every flagged native typed callback from an inactive tracker leaves the tracker and the flag unchanged. -/
theorem typed_inactive (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : FlagState n KemSK ProviderState P mldsa)
    (inactive : before.2.1.active = false)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × FlagState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    result.2.2 = before.2 := by
  cases query with
  | inl coin =>
    simp only [typed, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    rfl
  | inr command => cases command with
    | build handle application =>
      simp only [typed, StateT.run, support_map, Set.mem_image] at supported
      obtain ⟨built, reached, rfl⟩ := supported
      exact frontend_inactive setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer
        reservePeer mldsa handle application _ inactive built reached
    | _ =>
      simp only [typed, StateT.run, support_map, Set.mem_image] at supported
      obtain ⟨found, _, rfl⟩ := supported
      rfl

/-- The flagged native typed Build of a frozen eligible challenge from an active tracker keeps it active and preserves `Raised`. -/
theorem typed_build (handle : Nat) (application : Option (Slice U8)) (before : FlagState n KemSK ProviderState P mldsa)
    (active : before.2.1.active = true) (raisedBefore : Raised before.2)
    (protectedBuild : ∀ frame : PublicState P,
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source keyView failure allocation erased helper sign
        writer reservePeer) ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.1.server)).run
        frame).AllQueriesSatisfy (Protected setup seed scalar candidate))
    (result : RustM (Option (U64 × Pqxdh.Bytes)) × FlagState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      (.inr (.build handle application))).run before)) :
    result.2.2.1.active = true ∧ Raised result.2.2 := by
  simp only [typed, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨built, reached, rfl⟩ := supported
  exact frontend_raised setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer
    reservePeer mldsa handle application _ active raisedBefore protectedBuild built reached

end Typed


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.demand_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.demand_hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Ghost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Ghost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.raised' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.raised

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Raised' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Raised

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.Protected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_inactive_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_inactive_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.FrontendState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.FrontendState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_raised' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend_raised

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.FlagState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.FlagState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_build
