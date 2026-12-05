-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal
/-! Whole-program entry factor of the archival later-disclosure argument, and its entry value-request count.

The archival indexed uniform-root observation `ArchivalIndexedNativeSecurity.uniformObservation` runs the whole indexed template program (first phase, capture, normalized reveal and adaptive post continuation) on the archival Codex service, whose Server state carries the private registration roots, under the lazily sampled uniform 32-byte root oracle. This module builds the root-free counterpart `entryClient`: the same KEM preparation and the same unchanged template program, run on the later-disclosure entry service `EntryCallbacks.service` from the cold entry state `EntryCallbacksBoundary.coldOf`. Its only key-schedule material is the complete 108-byte entry read from the entry oracle of `RootDerivationHybrid.Spec`.

`program_real` composes the per-callback couplings of `EntryCallbacksReal` (`family_real_masked`, `post_real_masked`, `get_view_masked`) over an arbitrary template program. The template reads the Server state only through the root-independent projection of `EntryCallbacksBoundary.program_view`, so the program is first rewritten as the projected template under `EntryCallbacksBoundary.observe`; on the projected interface the two services answer every query with equal replies. The joint relation carried through the run is `EntryCallbacks.Joint` together with the masking invariant `maskEntry e = e`; the relational composition is a nested-`StateT` version of VCVio's `relTriple_simulateQ_run`.

`entry_factor` states that the archival uniform-root observation and the hybrid-0 (real, every entry derived by `fromRoot` from a fresh uniform root) game of `RootDerivationHybrid` on `entryClient` have the same output distribution, for every initial state of a supported actual startup. `entry_factor_of_empty` is the same statement under the structural fact that the started Server has no session yet, which is what the cold coupling needs and what every supported startup satisfies (`EntryCallbacksBoundary.start_sessions`). `entry_bounded` shows that `entryClient` issues at most A+F entry value requests under the original public budget: the template program makes at most A+F Accept-or-Finish low calls (`ArchivalIndexedAgreementBounds.program_counted` with `ArchivalAgreementBudgets.public_agreements`), each of which issues at most one value request, and every other query issues none (`EntryCallbacks.service_bound`). Repeated Message coordinates are answered from the table and consume no fresh hybrid index. No cryptographic assumption, probability bound or whole-execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhCorrelatedExpand (RootSpec rootCoins)
open OracleComp.ProgramLogic.Relational (RelTriple relTriple_bind relTriple_pure_pure relTriple_post_mono relTriple_map relTriple_symm
  relTriple_refl)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks (Joint maskEntry)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec realImpl)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)

/-! ## Nested relational simulation -/

/-- Nested-`StateT` relational simulation: if two two-level interpreters answer every query with equal replies while preserving a relation of the joint (outer, inner) states, then so do their runs of any program. -/
private theorem nested_run {ι ι₁ ι₂ : Type} {spec : OracleSpec ι} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ₁ τ₁ σ₂ τ₂ α : Type}
    (red₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁))) (impl₁ : QueryImpl spec₁ (StateT τ₁ ProbComp))
    (red₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂))) (impl₂ : QueryImpl spec₂ (StateT τ₂ ProbComp))
    (related : σ₁ × τ₁ → σ₂ × τ₂ → Prop)
    (step : ∀ (query : spec.Domain) (s₁ : σ₁) (t₁ : τ₁) (s₂ : σ₂) (t₂ : τ₂), related (s₁, t₁) (s₂, t₂) →
      RelTriple ((simulateQ impl₁ ((red₁ query).run s₁)).run t₁) ((simulateQ impl₂ ((red₂ query).run s₂)).run t₂)
        (fun left right => left.1.1 = right.1.1 ∧ related (left.1.2, left.2) (right.1.2, right.2)))
    (work : OracleComp spec α) :
    ∀ (s₁ : σ₁) (t₁ : τ₁) (s₂ : σ₂) (t₂ : τ₂), related (s₁, t₁) (s₂, t₂) →
      RelTriple ((simulateQ impl₁ ((simulateQ red₁ work).run s₁)).run t₁) ((simulateQ impl₂ ((simulateQ red₂ work).run s₂)).run t₂)
        (fun left right => left.1.1 = right.1.1 ∧ related (left.1.2, left.2) (right.1.2, right.2)) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    intro s₁ t₁ s₂ t₂ start
    simp only [simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, start⟩
  | query_bind query next ih =>
    intro s₁ t₁ s₂ t₂ start
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    refine relTriple_bind (step query s₁ t₁ s₂ t₂ start) ?_
    rintro ⟨⟨reply₁, s₁'⟩, t₁'⟩ ⟨⟨reply₂, s₂'⟩, t₂'⟩ ⟨same, after⟩
    simp only at same after
    subst same
    exact ih reply₁ s₁' t₁' s₂' t₂' after

/-! ## Template-level coupling -/

section Compose
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι Value : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

local notation "entrySvc" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service setup checks representation
  created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
  reservePeer erased helper

local notation "codexSvc" => RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs
  publicKey challenge

/-- The joint relation carried through the template run: the joint entry/Codex relation and the masking invariant of the entry state. -/
private def Related
    (entry : State n mlSource KemSK P × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK) × PqxdhCorrelatedExpand.RootOracle.QueryCache) : Prop :=
  Joint setup.source setup.hmac entry codex ∧ maskEntry entry.1 = entry.1

/-- One projected template query: the entry service under the real entry service and the Codex service under the uniform-root service, both behind `EntryCallbacksBoundary.observe`, give equal replies and keep `Related`. -/
private theorem view_step (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.ViewSpec.Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (related : Related setup (before, state) (codex, cache)) :
    RelTriple
      ((simulateQ (realImpl setup.source)
        (((entrySvc selectedAccept ∘ₛ
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe (n := n) (mlSource := mlSource) created)
            query).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        (((codexSvc selectedAccept ∘ₛ
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe (n := n) (mlSource := mlSource) created)
            query).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Related setup (left.1.2, left.2) (right.1.2, right.2)) := by
  obtain ⟨joint, masked⟩ := related
  rcases query with ⟨ordinal, query⟩ | (getQuery | postQuery)
  · simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe,
      simulateQ_spec_query]
    refine relTriple_post_mono
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real_masked setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer
        erased helper selectedAccept query ordinal before state codex cache masked joint) ?_
    intro left right holds
    exact ⟨holds.1, holds.2.1, holds.2.2⟩
  · cases getQuery
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe,
      simulateQ_map, simulateQ_spec_query, StateT.run_map]
    apply relTriple_map
    refine relTriple_post_mono (relTriple_symm
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view_masked setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer
        erased helper selectedAccept before state codex cache masked joint)) ?_
    intro left right holds
    exact ⟨holds.1.symm, holds.2.1, holds.2.2⟩
  · simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe,
      simulateQ_spec_query]
    refine relTriple_post_mono
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real_masked setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer
        erased helper selectedAccept postQuery before state codex cache masked joint) ?_
    intro left right holds
    exact ⟨holds.1, holds.2.1, holds.2.2⟩

/-- Whole-template coupling: from jointly related states with a masked entry state, the entry service under the real entry service and the Codex service under the uniform-root service run any template program (any initial client, archive, first phase and adaptive post continuation) with equal outputs and jointly related, masked poststates. -/
theorem program_real (selectedAccept : Nat) (initialClient : RegistrationNativeKemServerState.State n mlSource) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (masked : maskEntry before = before)
    (joint : Joint setup.source setup.hmac (before, state) (codex, cache)) :
    RelTriple
      ((simulateQ (realImpl setup.source)
        ((simulateQ (entrySvc selectedAccept)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initialClient past first after)).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((simulateQ (codexSvc selectedAccept)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initialClient past first after)).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Joint setup.source setup.hmac (left.1.2, left.2) (right.1.2, right.2) ∧
        maskEntry left.1.2 = left.1.2) := by
  rw [← RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.program_view created initialClient past first after,
    ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine relTriple_post_mono (nested_run _ _ _ _ (Related setup)
    (fun query s₁ t₁ s₂ t₂ related => view_step setup checks representation created selected pairs publicKey challenge wire route
      reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query s₁ t₁ s₂ t₂
      related) _ before state codex cache ⟨joint, masked⟩) ?_
  intro left right holds
  exact holds

end Compose

/-! ## Lifted coins and the per-query entry allowance -/

/-- Lifted `ProbComp` coins under the real entry service leave the entry table unchanged. -/
private theorem real_lift {β : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (realImpl source) (OracleComp.liftComp work EntrySpec)).run state = (fun result => (result, state)) <$> work := by
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (realImpl source) (fun coin => realImpl source (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin, bind_map_left]
    exact bind_congr fun reply => ih reply

/-- Lifted `ProbComp` coins issue no entry value request. -/
private theorem coins_value_free {β : Type} (work : ProbComp β) :
    (OracleComp.liftComp work EntrySpec).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 :=
  IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (isQueryBoundP_false work 0)

/-- The per-query entry allowance is at most one on Accept-or-Finish template queries and zero on all others. -/
private theorem serviceCap_active {n : Nat} {mlSource : RegistrationNativeMldsa.Source}
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.serviceCap query ≤
      if RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.Active (n := n) (source := mlSource) query then 1 else 0 := by
  rcases query with ⟨ordinal, (coin | command) | refused⟩ | other
  · exact Nat.zero_le _
  · cases command with
    | accept raw =>
      split
      · exact Nat.le_refl _
      · next inactive => exact absurd (Or.inl rfl) inactive
    | finish owner raw =>
      split
      · exact Nat.le_refl _
      · next inactive => exact absurd (Or.inr rfl) inactive
    | _ => exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-! ## The configured entry client -/

section Configured
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

/-- Coins of a `ProbComp` lifted to the entry oracle (no value request). -/
noncomputable def coins {α : Type} (work : ProbComp α) : OracleComp EntrySpec α :=
  OracleComp.liftComp work EntrySpec

/-- The entry low family at the configuration's Codex ambient parameters (`ArchivalRootKemSource.baseOther`): the concrete wire, the platform routing, the agreement's converted identity and the configured platform services. -/
noncomputable def family (initial : RegistrationNativeExperiment.Initial n KemSK source) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Family n source KemSK P :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family setup checks configuration.agreement.representation
    initial.created selected pairs publicKey challenge RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.reserveFrame (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) exposed

/-- The entry template service at the configuration's Codex ambient parameters. -/
noncomputable def service (initial : RegistrationNativeExperiment.Initial n KemSK source) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (selectedAccept : Nat) : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.Service n source KemSK P :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service setup checks configuration.agreement.representation
    initial.created selected pairs publicKey challenge RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.reserveFrame (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept

/-- The cold entry state of an initial Server state (re-export of `EntryCallbacksBoundary.coldOf`). -/
def coldOf (client : RegistrationNativeKemServerState.State n source) (previous : P) : State n source KemSK P :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf client previous

/-- Root-free entry client: the actual KEM preparation, then the unchanged indexed template program (first phase, capture, normalized reveal, adaptive post) on the entry service from the cold entry state. It mirrors `ArchivalIndexedExpand.client`. -/
noncomputable def entryClient (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : OracleComp EntrySpec Bool := do
  let prepared ← coins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create selected)
  Prod.fst <$> (simulateQ (service configuration initial selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
      (RegistrationNativeKemServerState.project initial.state) []
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public))).run
    (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `entryClient` unfolds to the entry service `EntryCallbacks.service` at the configuration's parameters, run on the template program from `EntryCallbacksBoundary.coldOf`. -/
theorem entryClient_unfold (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    entryClient configuration bounds mode first after budget previous initial selectedAccept selected = (do
      let prepared ← OracleComp.liftComp
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create selected) EntrySpec
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service setup checks
          configuration.agreement.representation initial.created selected.val prepared.pairs prepared.publicKey prepared.challenge
          RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.reserveFrame
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
          configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept.val)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
          (RegistrationNativeKemServerState.project initial.state) []
          (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
          (after initial.public))).run
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
          (RegistrationNativeKemServerState.project initial.state) previous)) := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Archival whole-program entry factor, under the structural cold-start fact that the started Server has no session: the archival indexed uniform-root observation and the hybrid-0 game of the root-derivation hybrid on `entryClient` have the same output distribution. -/
theorem entry_factor_of_empty (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (empty : (RegistrationNativeKemServerState.project initial.state).server.sessions = [])
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation configuration bounds mode first after budget
        previous [] initial selectedAccept selected] =
      𝒟[RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid (fromRoot setup.source)
        (entryClient configuration bounds mode first after budget previous initial selectedAccept selected) 0] := by
  refine EvalDistEq.evalDist_eq (EvalDistEq.symm (OracleComp.ProgramLogic.Relational.evalDistEq_of_relTriple_eqRel ?_))
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.real_eq]
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation,
    PqxdhCorrelatedExpandHybrid.uniformGame, StateT.run'_eq]
  apply relTriple_map
  simp only [entryClient, RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client, coins, simulateQ_bind, StateT.run_bind,
    real_lift, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_uniform_lift, bind_map_left, map_pure,
    pure_bind, simulateQ_map, StateT.run_map]
  refine relTriple_bind (relTriple_refl _) ?_
  rintro prepared _ rfl
  apply relTriple_map
  refine relTriple_post_mono (program_real setup checks configuration.agreement.representation initial.created selected.val
    prepared.pairs prepared.publicKey prepared.challenge RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.reserveFrame (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept.val
    (RegistrationNativeKemServerState.project initial.state) []
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)
    (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous) (∅, 0)
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK)
      (RegistrationNativeKemServerState.project initial.state, previous)) ∅
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_start_masked initial previous)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_joint setup.source setup.hmac
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots (RegistrationNativeKemServerState.project initial.state)
      previous empty)) ?_
  intro left right holds
  exact holds.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Archival whole-program entry factor for every initial state of a supported actual startup: the archival indexed uniform-root observation and the hybrid-0 game (every entry derived by `fromRoot` from a fresh uniform root) of the root-derivation hybrid on `entryClient` have the same output distribution. -/
theorem entry_factor (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation configuration bounds mode first after budget
        previous [] initial selectedAccept selected] =
      𝒟[RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid (fromRoot setup.source)
        (entryClient configuration bounds mode first after budget previous initial selectedAccept selected) 0] :=
  entry_factor_of_empty configuration bounds mode first after budget previous initial
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.start_sessions setup source ensureInit identityIndex
      serverKeyId initial started) selectedAccept selected

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Entry value-request count: under the original public budget, `entryClient` issues at most A+F value requests to the entry oracle (Accept prefetch plus Finish challenge); KEM preparation, Get, post work and all other callbacks issue none. -/
theorem entry_bounded
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (entryClient configuration bounds mode first after budget previous initial selectedAccept selected).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output))
      (budget.accept + budget.finish) := by
  unfold entryClient
  rw [← Nat.zero_add (budget.accept + budget.finish)]
  apply isQueryBoundP_bind (coins_value_free _)
  intro prepared _
  apply (isQueryBoundP_map_iff _ _ _).2
  have counted := RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_counted (n := n) (source := source)
    initial.created (RegistrationNativeKemServerState.project initial.state) []
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)
    (budget.accept + budget.finish)
    (RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.public_agreements setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds mode (first initial.public) budget (bounded initial.public))
  exact counted.simulateQ_run_of_step
    (fun query active state => by
      have bound := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_bound setup checks
        configuration.agreement.representation initial.created selected.val prepared.pairs prepared.publicKey prepared.challenge
        RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.reserveFrame
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
        configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept.val query state
      have capped : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.serviceCap (n := n) (mlSource := source) query ≤ 1 := by
        simpa only [active, ↓reduceIte] using serviceCap_active (n := n) (mlSource := source) query
      exact bound.mono capped)
    (fun query inactive state => by
      have bound := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_bound setup checks
        configuration.agreement.representation initial.created selected.val prepared.pairs prepared.publicKey prepared.challenge
        RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.reserveFrame
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
        configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept.val query state
      have capped : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.serviceCap (n := n) (mlSource := source) query ≤ 0 := by
        simpa only [inactive, ↓reduceIte] using serviceCap_active (n := n) (mlSource := source) query
      exact bound.mono capped)
    _

end Configured

#guard_full_output_values entryClient excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values entryClient includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf,
  RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare]
#guard_full_output_values program_real includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real_masked,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view_masked, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real_masked,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.program_view]
#guard_full_output_values entry_factor_of_empty includes [program_real, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.cold_joint,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_start_masked, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.real_eq]
#guard_full_output_values entry_factor includes [entry_factor_of_empty]
#guard_full_output_values entry_bounded includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service_bound,
  RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_counted, RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.public_agreements]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.program_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.family
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.service
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coldOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coldOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient_unfold
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor_of_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor_of_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_bounded
