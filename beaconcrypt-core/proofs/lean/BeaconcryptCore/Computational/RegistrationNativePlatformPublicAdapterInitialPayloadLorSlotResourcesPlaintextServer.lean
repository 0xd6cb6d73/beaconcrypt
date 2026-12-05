-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds
/-! Every actual moved-token Server Build leaf preserves the joined Slice size certificate. Pin, transcript hashing, reservation and occupancy remain public-only, and the admitted material callback uses the literal selected stage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer
open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage (StageSized)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds (ServerPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open AdaptiveCtxDynamicKnownBounds (PlaintextCost)
open CtxRomAuth
variable {n : Nat} {P E S A : Type}

def ServerSized (maximum : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Prop
  | .inl _ => True
  | .inr query => StageSized maximum query

private theorem true_queries {I X : Type} {spec : OracleSpec I} (work : OracleComp spec X) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih => exact ⟨trivial, ih⟩

private theorem server_free_sized (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) A)
    (maximum : Nat) (free : work.IsQueryBoundP ServerPrivate 0) : work.AllQueriesSatisfy (ServerSized maximum) := by
  classical
  have absent : work.AllQueriesSatisfy (fun query => ¬ ServerPrivate query) :=
    (isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using free)
  apply absent.mono
  intro query noPrivate
  cases query with
  | inl message => trivial
  | inr query =>
    cases query with
    | inl effect => trivial
    | inr query =>
      rcases query with ((coin | (hash | input)) | raw) | known <;>
        simp_all [ServerSized, ServerPrivate, StageSized, StagePrivate, Sized, PlaintextCost,
          AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, IsPrivate]

/-- The actual stage embedding preserves each size certificate. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (bounded : work.AllQueriesSatisfy (StageSized Usize.max)) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work).AllQueriesSatisfy (ServerSized Usize.max) := by
  apply RegistrationNativePlaintextPredicates.simulate_queries _ _ _ work bounded
  intro query fits
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage, AllQueriesSatisfy,
    isQueryBound_query_iff, ServerSized] using fits

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (placeholder : ratchet.RatchetMaterial)


/-- The actual admitted service derives its submitted size from the source stage; all other leaves add no selected plaintext. -/
theorem target (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder query).run before).AllQueriesSatisfy (ServerSized (n := n) Usize.max) := by
  cases query with
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left]
    rw [allQueriesSatisfy_query_bind_iff]
    refine ⟨trivial, ?_⟩
    intro choice
    cases choice with
    | none => trivial
    | some choice =>
      apply stage
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.dispatch source view failure allocation erased helper sign writer
        selectedSlot knownKeys control initial placeholder choice before
  | adHash pending | pin current | reserve | present keyId =>
    apply server_free_sized _ Usize.max
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target source view failure allocation erased helper sign writer reserve
        selectedSlot knownKeys placeholder _ before

/-- The complete actual one-use Build program reaches at most one private initial-record operation, including all cancellation and native failure paths. -/
theorem build (handle : Nat) (application : Option (Slice U8)) (front : RegistrationServerMaterialFrontend.State)
    (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application front).run before).AllQueriesSatisfy (ServerSized (n := n) Usize.max) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build
  apply RegistrationNativePlaintextPredicates.simulate_run_queries _ (fun _ => True) _ _ (true_queries _) _ before
  intro query current _
  exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder query current

/-- The full current native response projection preserves the explicit initial-record charge and the original persistent platform work. -/
theorem native {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application).run before).AllQueriesSatisfy (ServerSized (n := n) Usize.max) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
    build source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder handle application
      before.1.1.server ((before.1.1.environment.receipts, before.1.2), before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.ServerSized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.ServerSized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.native
