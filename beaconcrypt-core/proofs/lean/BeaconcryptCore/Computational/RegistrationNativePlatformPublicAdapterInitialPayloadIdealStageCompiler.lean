-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
/-! The actual selected initial stage is retyped to one public ideal CTX branch beside the unchanged restricted World interface. Its record, public signing/hash/coin suffix and installation contain no raw/known requests. The source-derived certificate eliminates impossible constructors without inventing replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler
open BeaconcryptCore.Refinement
open CtxRomAuth
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {P E S A B : Type}
abbrev Source (n : Nat) := RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n
abbrev Public (n : Nat) := EnvEffects n + RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec

def ctx : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec (OracleComp (Public n)) :=
  fun query => (Public n).query (.inr query)

def Allowed : (Source n).Domain → Prop
  | .inl _ => True
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed query
abbrev Spec (n : Nat) : OracleSpec {query : (Source n).Domain // Allowed query} := fun query => (Source n).Range query.val

def publicQuery : QueryImpl (Spec n) (OracleComp (Public n))
  | ⟨.inl query,_⟩ => (Public n).query (.inl query)
  | ⟨.inr query,allowed⟩ => simulateQ ctx
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.publicQuery ⟨query,allowed⟩)

noncomputable def restrict : (work : OracleComp (Source n) A) → AllQueriesSatisfy work Allowed → OracleComp (Spec n) A
  | .pure value,_ => pure value
  | .queryBind query next,allowed => do
    let reply ← (Spec n).query ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩
    restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

noncomputable def compile (work : OracleComp (Source n) A) (allowed : AllQueriesSatisfy work Allowed) : OracleComp (Public n) A :=
  simulateQ publicQuery (restrict work allowed)

/-- The exact source stage sequencing is retained in the public ideal AST. -/
theorem compile_bind (work : OracleComp (Source n) A) (next : A → OracleComp (Source n) B)
    (first : AllQueriesSatisfy work Allowed) (later : ∀ value, AllQueriesSatisfy (next value) Allowed) :
    compile (work >>= next) (allQueriesSatisfy_bind first later) = compile work first >>= fun value => compile (next value) (later value) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query tail ih =>
    change (do
      let reply ← publicQuery ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
      compile (tail reply >>= next) _) = _
    rw [show compile (liftM ((Source n).query query) >>= tail) first = (do
      let reply ← publicQuery ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
      compile (tail reply) _) from rfl]
    rw [bind_assoc]
    exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp first).2 reply)

/-- Definitionally equal source stage programs keep their internally supplied certificates. -/
theorem compile_congr {left right : OracleComp (Source n) A}
    (same : left = right) (first : AllQueriesSatisfy left Allowed) (second : AllQueriesSatisfy right Allowed) :
    compile left first = compile right second := by
  cases same
  rfl

/-- Every internally certified record query keeps its same public ideal interpretation when embedded in the actual Stage interface. -/
theorem ctx_safe (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A)
    (safe : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr ((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).1)
      (fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).2 reply))

/-- The literal embedded record compiles to the same constructed public ideal record, with no extra effect or selected key. -/
theorem ctx_program (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A)
    (safe : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed) :
    compile (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work) (ctx_safe work safe) =
      simulateQ ctx (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile work safe) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    change (do
      let reply ← simulateQ ctx (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.publicQuery
        ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).1⟩)
      compile (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (next reply)) _) = _
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind _ _
      ((allQueriesSatisfy_query_iff query _).mpr ((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).1)
      (((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).2),
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_query query
        ((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).1, simulateQ_bind]
    exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp safe).2 reply)

private theorem effects_safe (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query) Allowed := by
  rcases query with (nativeCoin | capability) | externalCoin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects, allQueriesSatisfy_query_iff]
    trivial
  · cases capability <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, PqxdhServerAuthCtxAmbient.hash, Allowed,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed]
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, PqxdhServerAuthCtxAmbient.coin, Allowed,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed]

private theorem effects_program_safe (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A) :
    AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (effects_safe query) ih

/-- Original source publication and external platform work stay within literal public World/hash/coin effects. -/
theorem lower_safe (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) (before : S) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work).run before) Allowed :=
  effects_program_safe (work.run before)

private theorem world_safe (work : OracleComp (EnvEffects n) A) :
    AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) ih

def Safe (work : StateT S (OracleComp (Source n)) A) : Prop := ∀ before, AllQueriesSatisfy (work.run before) Allowed

private theorem bind_safe (work : StateT S (OracleComp (Source n)) A) (next : A → StateT S (OracleComp (Source n)) B)
    (first : Safe work) (later : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro before
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (first before) (fun result => later result.1 result.2)

/-- The entire literal selected record/publication/install stage has a closed no-opening/no-known-service certificate, including every failure and nonce refusal. -/
theorem selected_safe
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial) :
    Safe (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer control initial reference placeholder) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  apply bind_safe
  · intro before
    exact ctx_safe _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record_safe _ _ initial placeholder reference.nonce RegistrationBoundPublication.fixedSeed before)
  · intro completed
    cases completed with
    | none => intro before; trivial
    | some completed =>
      apply bind_safe
      · cases completed with
        | fail error | div => intro before; trivial
        | ok result => cases result with
          | Err previous => intro before; trivial
          | Ok response => exact lower_safe _
      · intro published
        apply bind_safe
        · intro before
          simp only [StateT.run_lift, bind_pure_comp]
          apply (isQueryBound_map_iff _ _ () _ _).mpr
          exact world_safe _
        · intro _ before
          trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.selected_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.selected_safe
