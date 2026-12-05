-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy
/-! Private root/test instrumentation preserves the original initialized observer. An ordinary embedded client has the same physical decision and cannot add read observations; its read history is fresh for every witness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction LiveRespects depthBound)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)

/-- The actual instrumented profile is exactly the original live-disclosure profile for every physical observer. -/
theorem recordGame_instrumented
    (decision : RegistrationNativeExperiment.Public → Value × RegistrationNativeLedger.State →
      RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n KemSK R P source) → Bool) :
  RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration identityIndex identifier rng bounds .P adversary
    (fun publication output => match output.1 with
      | .ok (value, returned) => decision publication value (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2)
      | .fail _ | .div => false) =
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds .P adversary
    (fun created credential publication result => decision publication (result.1, result.2.1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration created credential result.2)) :=
  RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary decision

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers [AdapterServerConstructorPrimitive.Standard] in
/-- Removing only the private read trace commutes with the original successful-outcome observer; failure and divergence keep their original false score. -/
theorem physical_observe_alignment
    (decision : RegistrationNativeExperiment.Public → Value × RegistrationNativeLedger.State →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool)
    (publication : RegistrationNativeExperiment.Public)
    (output : RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Outcome n KemSK R P (Value × RegistrationNativeLedger.State) source) :
  (RegistrationNativePlatformPublicAdapterExecution.observe decision publication (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1 =
    match output.1 with
    | .ok (value, returned) => decision publication value
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2))
    | .fail _ | .div => false := by
  rcases output with ⟨outcome, reached⟩
  cases outcome <;> rfl

variable (adversary₀ : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) Value)

/-- An embedded ordinary client recovers the original initialized profile with the original physical decision. -/
theorem recordGame_no_disclosure
    (decision : RegistrationNativeExperiment.Public → Value × RegistrationNativeLedger.State →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool) :
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds .P
    (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source) (KemSK := KemSK) .P) (adversary₀ publication))
    (fun created credential publication result => decision publication (result.1, result.2.1)
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration created credential result.2))) =
  RegistrationNativePlatformPublicAdapterExecution.profile (n := n) configuration identityIndex identifier rng bounds .P adversary₀ decision := by
  have bridge := recordGame_instrumented (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds correct
    (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source) (KemSK := KemSK) .P) (adversary₀ publication))
    (fun publication value stored => decision publication value (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore stored))
  refine bridge.symm.trans ?_
  have original := RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure (n := n) configuration identityIndex identifier rng bounds .P adversary₀ decision
  simpa only [physical_observe_alignment] using original

section TraceHistory
omit [AdapterServerConstructorPrimitive.Standard]
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential
local notation "ModelState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential
local notation "history" => RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential

/-- An actual non-read lower callback only advances the history clock, regardless of its reply or reached source state. -/
private theorem low_history (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Trace)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope query).run before)) :
    (history result.2).observations = (history before).observations := by
  have mapped : Prod.map id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace configuration created credential) result ∈
      support (Prod.map id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace configuration created credential) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope query).run before) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.low_erase] at mapped
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler, StateT.run] at mapped
  obtain ⟨actual, _, same⟩ := OracleComp.mem_support_map_peel _ _ mapped
  have fields := congrArg (fun z => z.2.2.observations) same
  simpa only [Prod.map_def, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace,
    RegistrationNativePlatformPublicAdapterLiveFsWitness.history, RegistrationNativePlatformPublicAdapterLiveDisclosure.tick] using fields

/-- The complete original inner ledger work cannot add read observations to the actual instrumented trace. -/
private theorem low_program_history (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    {A : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Trace)
    (result : A × Trace)
    (reached : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope) work).run before)) :
    (history result.2).observations = (history before).observations := by
  apply OracleComp.simulateQ_run_preservesInv
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope)
    (fun state => (history state).observations = (history before).observations) _ work before rfl result reached
  intro query state held actual supported
  exact (low_history configuration correct created credential currentScope query state actual supported).trans held

/-- Every embedded ordinary query keeps the actual read observations; tests and fresh sends retain their full original effects. -/
private theorem query_history (serverKid : U64)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × ModelState)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds .P (.inl query)).run before)) :
    (history result.2.2).observations = (history before.2).observations := by
  have expanded : ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds .P (.inl query)).run before) =
      (fun actual => (actual.1.1, actual.1.2, actual.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential query before))
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) serverKid bounds .P query).run before.1)).run before.2 := by
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk]
  rw [expanded] at reached
  obtain ⟨actual, supported, same⟩ := OracleComp.mem_support_map_peel _ _ reached
  subst result
  exact low_program_history configuration correct created credential _ _ before.2 actual supported

/-- The whole adaptive ordinary client, embedded into the read-capable interface, preserves the actual read-observation list. -/
theorem no_disclosure_history (serverKid : U64)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) Value)
    (before : ModelState) (result : Value × ModelState)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds .P)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source) (KemSK := KemSK) .P) work)).run before)) :
    (history result.2.2).observations = (history before.2).observations := by
  have handlers :
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (n := n) configuration created credential correct serverKid bounds .P ∘ₛ
        RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source) (KemSK := KemSK) .P : QueryImpl (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) (StateT ModelState ProbComp)) =
      (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (n := n) configuration created credential correct serverKid bounds .P (.inl query)) := by
    funext query state
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed, simulateQ_spec_query]
  rw [← QueryImpl.simulateQ_compose, handlers] at reached
  apply OracleComp.simulateQ_run_preservesInv
    (spec := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) (σ := ModelState)
    (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds .P (.inl query))
    (fun state => (history state.2).observations = (history before.2).observations) _ work before rfl result reached
  intro query state held actual supported
  exact (query_history configuration bounds correct created credential serverKid query state actual supported).trans held
end TraceHistory

variable (previous : P)

/-- Every actual supported initialized embedded run has no read observations and is fresh for every witness; its history clock may still advance. -/
theorem no_disclosure_fresh
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds .P)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source) (KemSK := KemSK) .P) (adversary₀ ready.initial.public))).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration ready.initial.created ready.initial.credential result.2.2).observations = [] ∧
    ∀ (budget : PqxdhDeploymentInterface.Budget) (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget),
      RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh w (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration ready.initial.created ready.initial.credential result.2.2) := by
  have empty := no_disclosure_history configuration bounds correct ready.initial.created ready.initial.credential ready.initial.public.serverKeyId
    (adversary₀ ready.initial.public) _ result reached
  have initial_empty :
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).2).observations = [] := by
    rfl
  have observations := empty.trans initial_empty
  refine ⟨observations, ?_⟩
  intro budget w
  generalize history_eq : RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration ready.initial.created ready.initial.credential result.2.2 = actual at observations ⊢
  rcases actual with ⟨position, entries⟩
  dsimp only at observations
  subst entries
  exact RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_empty w position

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_instrumented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_instrumented
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_instrumented includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.physical_observe_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.physical_observe_alignment
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.physical_observe_alignment includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterExecution.observe,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_no_disclosure
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_no_disclosure includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.recordGame_instrumented,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.physical_observe_alignment,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_history
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_history includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.low_erase,
  OracleComp.simulateQ_run_preservesInv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_fresh
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_fresh includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyCompat.no_disclosure_history,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_empty]
