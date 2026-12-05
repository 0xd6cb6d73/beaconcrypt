-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache
/-! The actual real post client depends only on its incoming shared hash cache. Real HMAC instrumentation can be erased at arbitrary prior histories; choosing an empty ghost for that erasure does not initialize or justify a random-oracle prefix. Actual source resource bills remain on the original counter-bearing execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation (Book)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec

noncomputable def interpreter (hmac : HmacSha512) : QueryImpl Spec (StateT CtxRomAuth.CtxRO.QueryCache ProbComp)
  | .inl coin => StateT.lift (unifSpec.query coin)
  | .inr (.hmac key message) => pure (hmac.eval key message)
  | .inr (.hash bytes) => CtxRomAuth.ctxRandomOracle ((), bytes)

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Real post replies and the incoming shared hash cache are independent of the discarded real HMAC bookkeeping. -/
theorem real_query (hmac : HmacSha512) (selected : Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostCache.State) :
    Prod.map id Prod.fst <$>
      (RegistrationNativePlatformPublicAdapterArchivalPostCache.interpreter hmac
        (PqxdhJointDhExtractFamily.actualExtract hmac) selected).run before =
      (interpreter hmac selected).run before.1 := by
  cases selected with
  | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalPostCache.interpreter, interpreter,
        StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq]
  | inr selected =>
      cases selected with
      | hmac key message =>
          have same := congrArg (Functor.map (fun reply => (reply, before.1)))
            (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_real_reply hmac key message before.2)
          simpa only [RegistrationNativePlatformPublicAdapterArchivalPostCache.interpreter, interpreter,
            StateT.run, pure_apply, Functor.map_map, map_pure, Prod.map, id_eq] using same
      | hash bytes =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalPostCache.interpreter, interpreter,
            StateT.run, Functor.map_map, Prod.map, id_eq]
          exact id_map _

/-- Every adaptive real post continuation keeps exactly its actual reply and incoming shared hash cache. -/
theorem real_program {Value : Type} (hmac : HmacSha512) (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostCache.State) :
    Prod.map id Prod.fst <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPostCache.interpreter hmac
        (PqxdhJointDhExtractFamily.actualExtract hmac)) work).run before =
      (simulateQ (interpreter hmac) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (real_query hmac) work before

def source_project {n : Nat} {KemSK P : Type}
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) : CtxRomAuth.CtxRO.QueryCache :=
  before.1.world.primitive.2

/-- The entire actual source post client retains its literal reply and same prior hash cache after projecting only unobservable operational and accounting coordinates. -/
theorem source_program {n : Nat} {I KemSK P Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) :
    Prod.map id source_project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
        RegistrationNativePlatformMldsaProgram.coins) work).run before =
      (simulateQ (interpreter setup.hmac) work).run (source_project before) := by
  let book : Book := ⟨PqxdhJointDhExtractFamily.empty, []⟩
  have erased := congrArg (Functor.map (Prod.map id source_project))
    (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.program_erase setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins work (before, book)).symm
  have cached := congrArg (Functor.map (Prod.map id Prod.fst))
    (RegistrationNativePlatformPublicAdapterArchivalPostCache.source_program setup checks representation created
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac) work (before, book))
  have plain := real_program setup.hmac work
    (RegistrationNativePlatformPublicAdapterArchivalPostCache.project (before, book))
  simp only [Functor.map_map, Prod.map, id_eq, source_project,
    RegistrationNativePlatformPublicAdapterArchivalPostCache.project] at erased cached plain
  exact erased.trans (cached.trans plain)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.real_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.real_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.real_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.real_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache.source_program
