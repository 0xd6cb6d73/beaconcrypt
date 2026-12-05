-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled
/-! Initial Build and Finish use one private reference to the same ordinary CTX component. Their executable clients receive the nonce and post-record seed, while the selected key occurs only in the challenger interpreter. Other references run their actual known-key work against the same mutable cache. Repeated references share a history; equal key bytes at different references are permitted here and require a separate alias analysis. This operational provider does not itself establish the source root-to-reference assignment or its key distribution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
variable {P E A : Type}

/-- The reference is private simulator data. Both initial directions use the same reference and fixed private target decoder. -/
inductive Command where
  | seal (reference : Nat) (initial : RegistrationBoundKeySchedule.PublicInitial)
      (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
  | openRecord (reference : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
      (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)

def StageSpec : OracleSpec Command
  | .seal _ _ _ _ _ => RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result
  | .openRecord _ _ _ _ => RustM RegistrationBeaconRecordExecutor.Result

abbrev Spec := StageSpec + AdaptiveCtxDynamicKnownKeys.Spec

noncomputable def route (selected reference : Nat) (knownKeys : Nat → CtxKey) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)
  | .inl request =>
    if reference = selected then AdaptiveCtxDynamicKnownKeys.Spec.query (.inl request)
    else AdaptiveCtxDynamicKnownKeys.Spec.query (.inr
      ⟨reference, knownKeys reference, RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode, request⟩)
  | .inr known => AdaptiveCtxDynamicKnownKeys.Spec.query (.inr known)

/-- A selected reference uses one shared selected history for seals, openings and every repeated occurrence. -/
theorem route_selected (selected : Nat) (knownKeys : Nat → CtxKey) :
    route selected selected knownKeys = QueryImpl.ofLift AdaptiveCtxDynamicKnownKeys.Spec (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) := by
  funext query
  cases query <;> simp only [route, ite_true, QueryImpl.ofLift]

/-- Every other reference remains an ordinary known-key call with its stable reference-indexed history, even if its key bytes equal those of another reference. -/
theorem route_known (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (different : reference ≠ selected) (request : ReceiveSpec.Domain) :
    route selected reference knownKeys (.inl request) = AdaptiveCtxDynamicKnownKeys.Spec.query (.inr
      ⟨reference, knownKeys reference, RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode, request⟩) := by
  simp only [route, ite_eq_right different]

noncomputable def compile (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8)))) :
    QueryImpl Spec (StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl (.seal reference initial placeholder nonce seed) => fun before =>
    simulateQ (route selected reference knownKeys)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before)
  | .inl (.openRecord reference descriptor nonce seed) =>
    StateT.lift (simulateQ (route selected reference knownKeys)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed))
  | .inr request => StateT.lift (AdaptiveCtxDynamicKnownKeys.Spec.query request)

/-- Literal selected Build compilation has the actual fallible prefix join and writer client, with no selected key parameter. -/
theorem seal_selected (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((compile selected knownKeys allocation writer) (.inl (.seal selected initial placeholder nonce seed))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before := by
  simp only [compile, route_selected, simulateQ_ofLift_eq_self]
  rfl

/-- Literal selected Finish compilation uses that same selected component and fixed decoder. -/
theorem open_selected (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((compile selected knownKeys allocation writer) (.inl (.openRecord selected descriptor nonce seed))).run before =
      (fun answer => (answer, before)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed := by
  simp only [compile, route_selected, simulateQ_ofLift_eq_self, StateT.run_lift, bind_pure_comp]
  rfl

noncomputable def client (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (work : OracleComp Spec A) (before : P) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (A × P) :=
  (simulateQ (compile selected knownKeys allocation writer) work).run before

noncomputable def reduction (crypto : Pqxdh.Crypto) (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (work : OracleComp Spec A) (before : P) (others : ReductionState) :
    OracleComp ReceiveSpec ((A × P) × ReductionState) :=
  wrapped crypto (client selected knownKeys allocation writer work before) others

/-- The complete adaptive initial-stage provider is interpreted by one ordinary CTX challenger. The exact original platform state, every selected/known history and the same cache are retained; no source-run equality or distinct-key premise is assumed. -/
theorem interpretation (real : Bool) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (work : OracleComp Spec A) (before : P) (others : ReductionState) (challenger : AdaptiveCtxSharedModes.State) :
    AdaptiveCtxDynamicKnownKeys.erase <$>
      (simulateQ (AdaptiveCtxSharedModes.targetImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (reduction crypto selected knownKeys allocation writer work before others)).run challenger =
      (simulateQ (sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (client selected knownKeys allocation writer work before)).run (project (others, challenger)) :=
  schedule_interpretation real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key
    (client selected knownKeys allocation writer work before) others challenger

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_selected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_known' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.seal_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.seal_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.open_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.open_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.interpretation
