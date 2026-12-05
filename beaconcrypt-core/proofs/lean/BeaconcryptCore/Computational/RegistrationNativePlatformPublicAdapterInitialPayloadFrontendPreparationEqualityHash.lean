-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore
/-! The preparation comparison executes the concrete source transcript-hash operation. Other frontend leaves stay open for the later actual compiler, while public effects and their reached state remain in the same program. No caller selects associated data or supplies a hash-operation congruence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {P : Type}

abbrev Spec (n : Nat) := RegistrationNativePlatformServerFrontendProgram.Spec +
  RegistrationNativePlatformEffectCompiler.Spec n

def effects : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (OracleComp (Spec n)) :=
  fun query => (Spec n).query (.inr query)

def normalize : QueryImpl RegistrationNativePlatformServerFrontendProgram.Spec
    (StateT (PublicState P) (OracleComp (Spec n)))
  | .adHash pending => fun before => simulateQ effects
      ((RegistrationNativePlatformServerRestrictedService.adHash pending).run before)
  | query => StateT.lift ((Spec n).query (.inl query))

/-- The normalized hash leaf is precisely the concrete restricted source operation with its original reached public state and effects. -/
theorem adHash_source (pending : registration.ServerAdHash) (before : PublicState P) :
    (normalize (n := n) (.adHash pending)).run before =
      simulateQ effects ((RegistrationNativePlatformServerRestrictedService.adHash pending).run before) := rfl

open RegistrationPublicationKernelErasure (mapOk)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput (adApplication initialApplication)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Equal owned transcript requests execute the same concrete hash effect and completed binding; only retained private application data changes. -/
theorem adHash_application (application : Slice U8) (pending : registration.ServerAdHash) :
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
        normalize (n := n) (P := P) (.adHash (adApplication application pending)) =
      (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
        mapOk (initialApplication application) <$> reply) <$>
        ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          normalize (n := n) (P := P) (.adHash pending)) := by
  funext before
  simp only [map_apply, normalize, Functor.map_map]
  simp only [RegistrationNativePlatformServerRestrictedService.adHash, RegistrationServerAdHash.runWith,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adRequest]
  cases pending.request
  all_goals simp only [StateT.run_pure, StateT.run_bind, simulateQ_pure, simulateQ_bind,
    map_pure, map_bind, Functor.map_map, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adResume]
  all_goals rfl

open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore (Prepared)
open RegistrationNativePlatformServerFrontendProgram (reserve)
open RegistrationServerMaterialFrontend (State)

def application (right : Slice U8) : Prepared → Prepared
  | .finished reply before => .finished reply before
  | .demand control initial message before => .demand control (initialApplication right initial) message before

/-- Exact reservation/refusal behavior depends on the successful public initial fields, with only application replaced. -/
theorem afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))
    (right : Slice U8) (before : State) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message
        (mapOk (initialApplication right) <$> action) before =
      application right <$> RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message action before := by
  cases action with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]; rfl
  | div => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]; rfl
  | ok result => cases result with
    | Err previous => simp only [RawCtxMaterialInterpretation.rust_map_ok, mapOk,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]
    | Ok initial =>
      simp only [RawCtxMaterialInterpretation.rust_map_ok, mapOk,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_bind]
      apply bind_congr
      intro admitted
      cases admitted <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_pure, application]

private theorem rust_map_fail {X Y : Type} (f : X → Y) (error : Error) :
    f <$> (RustM.fail error : RustM X) = RustM.fail error := rfl

private theorem rust_map_div {X Y : Type} (f : X → Y) :
    f <$> (RustM.div : RustM X) = RustM.div := rfl

/-- Actual occupancy uses the same concrete transcript hash and original source refusals before returning its application-adjusted descriptor. -/
theorem afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (right : Slice U8)
    (same : lookup.application.val.length = right.val.length) (occupied : Bool) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.lookupApplication right lookup) message occupied before) =
      application right <$>
        simulateQ normalize
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message occupied before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.resume lookup right same occupied]
  cases lookup.resume occupied
  all_goals simp only [rust_map_fail, rust_map_div, RawCtxMaterialInterpretation.rust_map_ok,
    mapOk, simulateQ_pure, map_pure, application]
  all_goals cases ‹core.result.Result registration.ServerAdHash pqxdh.ServerState›
  all_goals simp only [simulateQ_pure, map_pure, application, simulateQ_bind,
    RegistrationNativePlatformServerFrontendProgram.adHash, simulateQ_spec_query, map_bind]
  all_goals rename_i selected
  all_goals dsimp only [RegistrationNativePlatformServerFrontendProgram.Reply]
  all_goals rw [← bind_map_left
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply)
    (normalize (n := n) (P := P) (.adHash (adApplication right selected)))
    (fun reply => simulateQ (normalize (n := n) (P := P))
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message reply before)),
    adHash_application]
  all_goals simp only [bind_map_left, afterResult, simulateQ_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.normalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.adHash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.adHash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.adHash_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.adHash_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.afterResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.afterResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.afterOccupancy
