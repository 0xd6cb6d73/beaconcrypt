-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeEntropy
import BeaconcryptCore.Computational.RegistrationNativeRecordPackage
import BeaconcryptCore.Computational.PqxdhRecordLiftLaterWorlds
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxBills
import BeaconcryptCore.Computational.CborRawRecordLiftBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds
/-! The post-extended gated World program for the archival later-disclosure experiment, generic in the native environment. It runs the existing gated native entropy program `RegistrationNativePlatformGatedNativeEntropy.program` of a Mode P first-phase adversary unchanged and, when that program reaches an outcome, runs an adaptive post continuation on the first-phase value and the final environment state. The post continuation speaks the archival post interface `RegistrationNativePlatformPublicAdapterArchivalPost.Spec`: its coins and its BLAKE2b hashes are forwarded to the World (the hashes through the shared `.hash` capability, so they are billed to the World hash ledger), and its HMAC queries are answered by the public function `hmac.eval`, as in the actual archival post interpreter. A failed first phase (no outcome) runs no post continuation.

The post phase issues no record request (`post_record_bound`). Hence the post-extended program inherits the record-count certificate of the first program (`records_of_first`), and every CTX category bill of the first program grows exactly by the post bill `postBill postCaps kind`: the post coin cap in the uniform ledger, the post hash cap in the hash ledger and nothing in the seal and raw ledgers; HMAC contributes nothing (`bills_of_first`, with world-level and arbitrary-prefix versions for later composition). These are resource statements only; this module makes no secrecy claim. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram
open RegistrationNativeEntropyInterface (Environment)
open PqxdhRecordLiftInterface (WorldSpec effectLift)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open PqxdhRecordLiftCtxBills (effectBill worldBill)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftIdeal (KeyMode CtxPrivate ctxInterpreter)
open PqxdhRecordLiftWorldCompiler (Label)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativePlatformPublicAdapterArchivalPostBounds (queryClass Respects)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec

variable {n : Nat} {E Failure Value Out Reader Response : Type}

/-- The post interface inside the World: coins and BLAKE2b hashes go to the World effects, HMAC is the public function. -/
def postWorld (hmac : PqxdhSecretInputKdf.HmacSha512) : QueryImpl PostSpec (OracleComp (WorldSpec n))
  | .inl coin => effectLift (.inl coin)
  | .inr (.hmac key message) => pure (hmac.eval key message)
  | .inr (.hash bytes) => effectLift (.inr (.hash bytes))

/-- The post step after the first program: no outcome stays no outcome; an outcome runs the continuation on the first-phase value and the final environment state and pairs its output with the value. -/
def postStep (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out) :
    Outcome E Value → OracleComp (WorldSpec n) (Outcome E (Value × Out))
  | none => pure none
  | some (born, (value, ledger), state) =>
      (fun output => some (born, ((value, output), ledger), state)) <$>
        simulateQ (postWorld hmac) (continuation value state)

/-- The post-extended gated World program: the exact Mode P gated native entropy program, then the post step. -/
noncomputable def program (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out) :
    OracleComp (WorldSpec n) (Outcome E (Value × Out)) :=
  RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKid bounds
    PqxdhDeploymentInterface.Mode.P work created initial >>= postStep hmac continuation

/-- The full post-extended World run under the record interpreter, exactly as `RegistrationNativePlatformGatedNativeEntropy.run` with the post-extended program and the setup's public HMAC. -/
noncomputable def run {I KemSK : Type} {baseSpec : OracleSpec I} (modes : Label n → KeyMode)
    (replace : Pqxdh.Bytes → Pqxdh.Bytes) (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (continuation : Value → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : CtxPrivate n) :
    ProbComp (RegistrationNativeEntropyRun.Result n E (Value × Out)) :=
  (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
    CborRawRecordOriginFlatten.interpret (ctxInterpreter modes replace setup codec) codec route
      (program env reserve setup.source.crypto codec serverKid bounds work created initial setup.hmac continuation)
      shell control secret

/-- The post-extended program is the first gated program followed by the post step, by definition. -/
theorem program_bind (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out) :
    program env reserve crypto codec serverKid bounds work created initial hmac continuation =
      RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKid bounds
        PqxdhDeploymentInterface.Mode.P work created initial >>= postStep hmac continuation := rfl

/-! ### Record requests -/

/-- The post interface embedding issues no record request of either kind, for every adaptive post continuation. -/
theorem post_record_bound (hmac : PqxdhSecretInputKdf.HmacSha512) (kind : PqxdhRecordLiftBudget.RecordKind)
    (adversary : OracleComp PostSpec Out) :
    (simulateQ (postWorld (n := n) hmac) adversary).IsQueryBoundP (PqxdhRecordLiftBudget.WorldRecord kind) 0 := by
  apply (isQueryBoundP_false adversary 0).simulateQ_of_step
  · intro _ impossible
    exact impossible.elim
  · rintro (coin | (⟨key, message⟩ | bytes)) _ <;>
      simp [postWorld, effectLift, isQueryBoundP_query_iff, PqxdhRecordLiftBudget.WorldRecord]

/-- The post step issues no record request on any first-program outcome. -/
theorem postStep_record_bound (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → E → OracleComp PostSpec Out) (kind : PqxdhRecordLiftBudget.RecordKind)
    (outcome : Outcome E Value) :
    (postStep (n := n) hmac continuation outcome).IsQueryBoundP (PqxdhRecordLiftBudget.WorldRecord kind) 0 := by
  rcases outcome with _ | ⟨born, ⟨value, ledger⟩, state⟩
  · trivial
  · exact (isQueryBoundP_map_iff _ _ 0).mpr (post_record_bound hmac kind _)

private theorem client_bind {Value' : Type} (first : OracleComp (WorldSpec n) (Outcome E Value))
    (next : Outcome E Value → OracleComp (WorldSpec n) (Outcome E Value')) :
    RegistrationNativeRecordPackage.client (first >>= next) =
      (simulateQ CborRecordWorldClient.handler first).run CborRecordWorldClient.initial >>= fun middle =>
        CborRecordWorldClient.client (RegistrationNativeRecordPackage.encode <$> next middle.1) middle.2 := by
  simp only [RegistrationNativeRecordPackage.client, CborRecordWorldClient.client, map_bind, simulateQ_bind,
    StateT.run_bind]

private theorem client_first (first : OracleComp (WorldSpec n) (Outcome E Value)) :
    RegistrationNativeRecordPackage.client first =
      (fun middle => RegistrationNativeRecordPackage.encode middle.1) <$>
        (simulateQ CborRecordWorldClient.handler first).run CborRecordWorldClient.initial := by
  simp only [RegistrationNativeRecordPackage.client, CborRecordWorldClient.client, simulateQ_map, StateT.run_map,
    Functor.map_map]

/-- A record-free continuation after any World prefix keeps the prefix's record certificate. -/
theorem records_of_bind {Value' : Type} (budget : PqxdhDeploymentInterface.Budget)
    (first : OracleComp (WorldSpec n) (Outcome E Value))
    (next : Outcome E Value → OracleComp (WorldSpec n) (Outcome E Value'))
    (free : ∀ kind outcome, (next outcome).IsQueryBoundP (PqxdhRecordLiftBudget.WorldRecord kind) 0)
    (bounded : PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client first)) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client (first >>= next)) := by
  intro kind
  have prefixBound := bounded kind
  rw [client_first, isQueryBoundP_map_iff] at prefixBound
  rw [client_bind]
  apply (isQueryBoundP_bind prefixBound (fun middle _ => ?_)).mono (Nat.le_of_eq (Nat.add_zero _))
  apply CborRecordWorldClient.client_bound
  exact (isQueryBoundP_map_iff _ _ 0).mpr (free kind middle.1)

/-- The post-extended program inherits the record certificate of the first gated program. -/
theorem records_of_first (budget : PqxdhDeploymentInterface.Budget) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out)
    (bounded : PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client
      (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKid bounds
        PqxdhDeploymentInterface.Mode.P work created initial))) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client
      (program env reserve crypto codec serverKid bounds work created initial hmac continuation)) :=
  records_of_bind budget _ _ (postStep_record_bound hmac continuation) bounded

/-! ### Category bills -/

/-- The World bill of one post query in one CTX ledger: a coin costs a World coin, a hash costs a World hash, HMAC costs nothing. -/
def postCost (kind : BudgetKind) : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain → Nat
  | .inl _ => effectBill kind .coin
  | .inr (.hmac _ _) => 0
  | .inr (.hash _) => effectBill kind .hash

/-- The post bill from the post caps (coins, HMAC, hashes): the coin cap in the uniform ledger, the hash cap in the hash ledger, nothing in the seal and raw ledgers. -/
def postBill (postCaps : Fin 3 → Nat) : BudgetKind → Nat
  | .uniform => postCaps 0
  | .hash => postCaps 2
  | .seal => 0
  | .raw => 0

/-- The post coin cap is the uniform-ledger post bill. -/
theorem postBill_uniform (postCaps : Fin 3 → Nat) : postBill postCaps .uniform = postCaps 0 := rfl
/-- The post hash cap is the hash-ledger post bill. -/
theorem postBill_hash (postCaps : Fin 3 → Nat) : postBill postCaps .hash = postCaps 2 := rfl
/-- The post phase adds nothing to the seal ledger. -/
theorem postBill_seal (postCaps : Fin 3 → Nat) : postBill postCaps .seal = 0 := rfl
/-- The post phase adds nothing to the raw ledger. -/
theorem postBill_raw (postCaps : Fin 3 → Nat) : postBill postCaps .raw = 0 := rfl
/-- Public HMAC post queries cost nothing in every ledger. -/
theorem postCost_hmac (kind : BudgetKind) (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    postCost kind (.inr (.hmac key message)) = 0 := rfl

/-- In effect-bill coordinates the post bill is the coin cap times the coin bill plus the hash cap times the hash bill. -/
theorem postBill_effect (postCaps : Fin 3 → Nat) (kind : BudgetKind) :
    postBill postCaps kind = effectBill kind .coin * postCaps 0 + effectBill kind .hash * postCaps 2 := by
  cases kind <;> simp [postBill, effectBill]

/-- Each post query is billed in the World exactly by `postCost`. -/
theorem postWorld_weighted (hmac : PqxdhSecretInputKdf.HmacSha512) (kind : BudgetKind) (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    Weighted (worldBill (n := n) kind) (postWorld hmac query) (postCost kind query) := by
  rcases query with coin | (⟨key, message⟩ | bytes)
  · exact (isQueryBound_query_iff _ _ _ _).mpr (Nat.le_refl _)
  · trivial
  · exact (isQueryBound_query_iff _ _ _ _).mpr (Nat.le_refl _)

private theorem indicator_weighted (postCaps : Fin 3 → Nat) (work : OracleComp PostSpec Out)
    (bounded : Respects postCaps work) (selected : Fin 3) (coefficient : Nat) :
    Weighted (fun query => if queryClass query = selected then coefficient else 0) work (coefficient * postCaps selected) :=
  PqxdhRecordLiftCtxProgramBounds.weighted_indicator (fun query => queryClass query = selected) coefficient work
    (postCaps selected) (bounded selected)

/-- A post continuation within the post caps has post cost at most the post bill in every CTX ledger. -/
theorem post_weighted (postCaps : Fin 3 → Nat) (work : OracleComp PostSpec Out) (bounded : Respects postCaps work)
    (kind : BudgetKind) : Weighted (postCost kind) work (postBill postCaps kind) := by
  have costs : ∀ selected : Fin 3, ∀ coefficient : Nat, (postCost kind = fun query =>
      if queryClass query = selected then coefficient else 0) → postBill postCaps kind = coefficient * postCaps selected →
      Weighted (postCost kind) work (postBill postCaps kind) := by
    intro selected coefficient cost bill
    rw [cost, bill]
    exact indicator_weighted postCaps work bounded selected coefficient
  cases kind
  · apply costs 0 1 _ (Nat.one_mul _).symm
    funext query
    rcases query with coin | (⟨key, message⟩ | bytes) <;> simp [postCost, queryClass, effectBill]
  · apply costs 2 1 _ (Nat.one_mul _).symm
    funext query
    rcases query with coin | (⟨key, message⟩ | bytes) <;> simp [postCost, queryClass, effectBill]
  · apply costs 0 0 _ (Nat.zero_mul _).symm
    funext query
    rcases query with coin | (⟨key, message⟩ | bytes) <;> simp [postCost, queryClass, effectBill]
  · apply costs 0 0 _ (Nat.zero_mul _).symm
    funext query
    rcases query with coin | (⟨key, message⟩ | bytes) <;> simp [postCost, queryClass, effectBill]

/-- On every first-program outcome the encoded post step has World bill at most the post bill. -/
theorem postStep_weighted (hmac : PqxdhSecretInputKdf.HmacSha512) (postCaps : Fin 3 → Nat)
    (continuation : Value → E → OracleComp PostSpec Out)
    (bounded : ∀ value state, Respects postCaps (continuation value state)) (kind : BudgetKind)
    (outcome : Outcome E Value) :
    Weighted (worldBill (n := n) kind) (RegistrationNativeRecordPackage.encode <$> postStep hmac continuation outcome)
      (postBill postCaps kind) := by
  rcases outcome with _ | ⟨born, ⟨value, ledger⟩, state⟩
  · trivial
  · unfold Weighted
    rw [isQueryBound_map_iff]
    unfold postStep
    rw [isQueryBound_map_iff]
    exact PqxdhRecordLiftCtxProgramBounds.weighted_simulate (postCost kind) (worldBill kind) (postWorld hmac) _ _
      (post_weighted postCaps _ (bounded value state) kind) (postWorld_weighted hmac kind)

/-- A World continuation with an encoded World bill `extra` after any World prefix adds `extra` to every scheduled CTX category bill of the prefix. -/
theorem bills_of_bind {Value' : Type} (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (kind : BudgetKind) (first : OracleComp (WorldSpec n) (Outcome E Value))
    (next : Outcome E Value → OracleComp (WorldSpec n) (Outcome E Value')) (bill extra : Nat)
    (continued : ∀ outcome, Weighted (worldBill kind) (RegistrationNativeRecordPackage.encode <$> next outcome) extra)
    (billed : Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule decode route (RegistrationNativeRecordPackage.client first) control) bill) :
    Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule decode route (RegistrationNativeRecordPackage.client (first >>= next)) control)
      (bill + extra) := by
  rw [client_first] at billed
  unfold PqxdhRecordLiftProtocol.schedule at billed ⊢
  rw [simulateQ_map, StateT.run_map] at billed
  unfold Weighted at billed
  rw [isQueryBound_map_iff] at billed
  rw [client_bind, simulateQ_bind, StateT.run_bind]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind (categoryCost kind) _ _ bill extra billed
  intro middle
  apply PqxdhRecordLiftCtxProgramBounds.weighted_run (worldBill kind) (categoryCost kind)
  · exact CborRawRecordLiftBounds.client_weighted (worldBill kind) _ extra (continued middle.1.1) middle.1.2
  · exact fun query state => PqxdhRecordLiftCtxBills.handler_categories kind decode route query state

/-- World-level bills: a first-program World bill `bill` gives the post-extended program World bill `bill + postBill postCaps kind`. -/
theorem world_bills_of_first (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out)
    (postCaps : Fin 3 → Nat) (bounded : ∀ value state, Respects postCaps (continuation value state))
    (kind : BudgetKind) (bill : Nat)
    (billed : Weighted (worldBill kind) (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec
      serverKid bounds PqxdhDeploymentInterface.Mode.P work created initial) bill) :
    Weighted (worldBill kind) (program env reserve crypto codec serverKid bounds work created initial hmac continuation)
      (bill + postBill postCaps kind) := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind (worldBill kind) _ _ bill _ billed
  intro outcome
  have encoded := postStep_weighted (n := n) hmac postCaps continuation bounded kind outcome
  unfold Weighted at encoded ⊢
  rwa [isQueryBound_map_iff] at encoded

/-- Scheduled CTX category bills: a first-program schedule bill `bill` gives the post-extended program schedule bill `bill + postBill postCaps kind`. -/
theorem bills_of_first (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out)
    (postCaps : Fin 3 → Nat) (bounded : ∀ value state, Respects postCaps (continuation value state))
    (kind : BudgetKind) (bill : Nat)
    (billed : Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto
        codec serverKid bounds PqxdhDeploymentInterface.Mode.P work created initial)) control) bill) :
    Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client
        (program env reserve crypto codec serverKid bounds work created initial hmac continuation)) control)
      (bill + postBill postCaps kind) :=
  bills_of_bind decode route control kind _ _ bill _ (postStep_weighted hmac postCaps continuation bounded kind) billed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.post_record_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.post_record_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_record_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_record_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_uniform' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_hash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_seal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postCost_hmac' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postCost_hmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_effect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld_weighted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.post_weighted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.post_weighted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_weighted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.world_bills_of_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.world_bills_of_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_first
