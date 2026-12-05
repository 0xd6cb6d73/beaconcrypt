import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets
import BeaconcryptCore.Computational.RegistrationNativeEntropyWorld

/-! Predicate transport of source plaintext lengths. These are structural resource facts about actual source compilers, without primitive security premises. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates

/-- Query predicates transfer through a stateful source compiler on every adaptive reply branch. -/
theorem simulate_run_queries {I J State Result : Type} {source : OracleSpec I} {target : OracleSpec J}
    (implementation : QueryImpl source (StateT State (OracleComp target)))
    (P : I → Prop) (Q : J → Prop) (work : OracleComp source Result)
    (bounded : work.AllQueriesSatisfy P)
    (step : ∀ query before, P query → ((implementation query).run before).AllQueriesSatisfy Q)
    (before : State) : ((simulateQ implementation work).run before).AllQueriesSatisfy Q := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => trivial
  | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at bounded
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact allQueriesSatisfy_bind (step query before bounded.1)
        (fun result => ih result.1 (bounded.2 result.1) result.2)

/-- Stateless source compilation preserves a query predicate on every reply branch. -/
theorem simulate_queries {I J Result : Type} {source : OracleSpec I} {target : OracleSpec J}
    (implementation : QueryImpl source (OracleComp target))
    (P : I → Prop) (Q : J → Prop) (work : OracleComp source Result)
    (bounded : work.AllQueriesSatisfy P)
    (step : ∀ query, P query → (implementation query).AllQueriesSatisfy Q) :
    (simulateQ implementation work).AllQueriesSatisfy Q := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at bounded
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact allQueriesSatisfy_bind (step query bounded.1) (fun reply => ih reply (bounded.2 reply))

/-- Continuation size certificates are needed only for outputs actually constructed by the source prefix. -/
theorem bind_queries_of_support {I First Result : Type} {spec : OracleSpec I}
    (first : OracleComp spec First) (next : First → OracleComp spec Result) (P : I → Prop)
    (bounded : first.AllQueriesSatisfy P)
    (continuation : ∀ value ∈ support first, (next value).AllQueriesSatisfy P) :
    (first >>= next).AllQueriesSatisfy P := by
  induction first using OracleComp.inductionOn with
  | pure value =>
      simpa only [pure_bind] using continuation value (by simp)
  | query_bind query rest ih =>
      rw [allQueriesSatisfy_query_bind_iff] at bounded
      rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
      refine ⟨bounded.1, fun reply => ih reply (bounded.2 reply) ?_⟩
      exact fun value member => continuation value
        ((mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query query reply, member⟩)

open RegistrationNativePlatformPublicAdapterPlaintextBudgets (InputBound)

/-- Native ordinary input bytes; administrative, hashing, and coin queries add no sealing plaintext. -/
def CoreBound (maximum : Nat) (query : RegistrationNativeInterface.Spec.Domain) : Prop :=
  InputBound maximum (.inl query)

/-- Existing mode-P projection changes only replies, so it preserves all submitted plaintext sizes. -/
theorem asModeO_bounded {Value : Type} (maximum : Nat) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (bounded : work.AllQueriesSatisfy (InputBound maximum)) :
    (RegistrationNativeInterface.asModeO mode work).AllQueriesSatisfy (InputBound maximum) := by
  cases mode with
  | O => exact bounded
  | P =>
      apply simulate_queries RegistrationNativeInterface.observeFull (InputBound maximum) (InputBound maximum) work bounded
      intro query fits
      simpa only [RegistrationNativeInterface.observe_project, AllQueriesSatisfy, isQueryBound_map_iff,
        isQueryBound_query_iff] using fits

/-- The original secrecy callback's core interface has the same plaintext operands. -/
def LegacyCoreBound (maximum : Nat) : PqxdhDeploymentInterface.Spec.Domain → Prop
  | .inr (.serverSend _ plaintext) => plaintext.length ≤ maximum
  | .inr (.beaconSend _ plaintext) => plaintext.length ≤ maximum
  | _ => True

/-- Increasing only the declared byte allowance preserves the source-input certificate. -/
theorem inputBound_mono {low high : Nat} (below : low ≤ high)
    (query : RegistrationNativeInterface.Query) (bounded : InputBound low query) : InputBound high query := by
  rcases query with (coin | command) | secrecy
  · trivial
  · cases command <;> simp only [InputBound] at bounded ⊢
    all_goals exact bounded.trans below
  · cases secrecy <;> simp only [InputBound] at bounded ⊢
    exact ⟨bounded.1.trans below, bounded.2.trans below⟩

/-- A uniform message has the requested length. -/
theorem uniformBytes_length (length : ℕ) :
    ∀ message ∈ support (PqxdhDeploymentSecrecy.uniformBytes length), message.length = length := by
  induction length with
  | zero =>
      intro message hmessage
      simp only [PqxdhDeploymentSecrecy.uniformBytes, support_pure, Set.mem_singleton_iff] at hmessage
      subst hmessage
      rfl
  | succ length ih =>
      intro message hmessage
      simp only [PqxdhDeploymentSecrecy.uniformBytes] at hmessage
      obtain ⟨_, _, hmessage⟩ := (mem_support_bind_iff _ _ _).mp hmessage
      obtain ⟨rest, hrest, hmessage⟩ := (mem_support_bind_iff _ _ _).mp hmessage
      obtain rfl := (mem_support_pure_iff _ _).mp hmessage
      simp only [List.length_cons, ih rest hrest]


/-- The fresh-message sampler itself requests only uniform coins. -/
theorem uniformBytes_coreBound (maximum length : Nat) :
    (PqxdhDeploymentSecrecy.uniformBytes length).AllQueriesSatisfy (LegacyCoreBound maximum) := by
  induction length with
  | zero => trivial
  | succ length ih =>
      simp only [PqxdhDeploymentSecrecy.uniformBytes]
      exact allQueriesSatisfy_bind (by simp [PqxdhDeploymentSecrecy.coin, AllQueriesSatisfy,
        isQueryBound_query_iff, LegacyCoreBound]) fun _ =>
        allQueriesSatisfy_bind ih fun _ => allQueriesSatisfy_pure _ _

/-- Sending the already bounded message uses exactly its original source bytes. -/
theorem send_coreBound (maximum : Nat) (handle : PqxdhDeploymentInterface.Handle)
    (plaintext : Pqxdh.Bytes) (bounded : plaintext.length ≤ maximum) :
    (PqxdhDeploymentSecrecy.send handle plaintext).AllQueriesSatisfy (LegacyCoreBound maximum) := by
  cases handle <;> simpa only [PqxdhDeploymentSecrecy.send, AllQueriesSatisfy, isQueryBound_query_iff,
    LegacyCoreBound] using bounded

/-- Actual secrecy admission bounds every emitted plaintext, including internally sampled fresh messages and all failure continuations. -/
theorem secrecy_coreBound {Reader Response : Type} (maximum : Nat) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (secrecy : PqxdhDeploymentInterface.Secrecy) (before : PqxdhDeploymentSecrecy.Ledger)
    (bounded : InputBound maximum (.inr secrecy)) :
    ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds (.inr secrecy)).run before).AllQueriesSatisfy
      (LegacyCoreBound maximum) := by
  cases secrecy with
  | test handle left right =>
      have sends (bit : Bool) : (PqxdhDeploymentSecrecy.send handle (if bit then right else left)).AllQueriesSatisfy
          (LegacyCoreBound maximum) := by
        apply send_coreBound
        cases bit
        · exact bounded.1
        · exact bounded.2
      simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run]
      split
      · cases present : before.test with
        | none =>
            exact allQueriesSatisfy_bind
              (by simp [PqxdhDeploymentSecrecy.drawBit, PqxdhDeploymentSecrecy.coin,
                AllQueriesSatisfy, isQueryBound_map_iff, isQueryBound_query_iff, LegacyCoreBound])
              (fun bit => allQueriesSatisfy_bind (sends bit) (fun _ => allQueriesSatisfy_pure _ _))
        | some session =>
            dsimp only
            split
            · exact allQueriesSatisfy_bind (sends session.bit) (fun _ => allQueriesSatisfy_pure _ _)
            · trivial
      · trivial
  | fresh handle length =>
      simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run]
      split
      · rename_i admitted
        refine bind_queries_of_support (PqxdhDeploymentSecrecy.uniformBytes length) _
          (LegacyCoreBound maximum) (uniformBytes_coreBound maximum length) ?_
        exact fun message supported => allQueriesSatisfy_bind
          (send_coreBound maximum handle message
            ((uniformBytes_length length message supported).le.trans (admitted.2.trans freshCap)))
          (fun _ => allQueriesSatisfy_pure _ _)
      · trivial

set_option backward.isDefEq.respectTransparency false in
/-- The native ML-pin embedding does not change secrecy-send plaintext operands. -/
theorem legacyLift_coreBound (maximum : Nat) (query : PqxdhDeploymentInterface.Spec.Domain)
    (bounded : LegacyCoreBound maximum query) :
    (RegistrationNativeLedger.legacyLift query).AllQueriesSatisfy (CoreBound maximum) := by
  rcases query with coin | command
  · simp only [RegistrationNativeLedger.legacyLift, AllQueriesSatisfy, isQueryBound_query_iff,
      CoreBound, InputBound]
  · cases command <;> rw [RegistrationNativeLedger.legacyLift, allQueriesSatisfy_query_iff]
    all_goals exact bounded

/-- Every actual native ledger callback preserves the cap on emitted ordinary source plaintext. -/
theorem native_ledger_coreBound {Reader Response : Type} (maximum : Nat) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (query : RegistrationNativeInterface.FullSpec.Domain) (before : RegistrationNativeLedger.State)
    (bounded : InputBound maximum query) :
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run before).AllQueriesSatisfy
      (CoreBound maximum) := by
  cases query with
  | inl core =>
      rw [RegistrationNativeLedger.query_forward, AllQueriesSatisfy, isQueryBound_map_iff, isQueryBound_query_iff]
      exact bounded
  | inr secrecy =>
      rw [RegistrationNativeLedger.query_secrecy, AllQueriesSatisfy, isQueryBound_map_iff]
      exact simulate_queries RegistrationNativeLedger.legacyLift (LegacyCoreBound maximum) (CoreBound maximum) _
        (secrecy_coreBound maximum crypto codec serverKid bounds freshCap secrecy before.ledger bounded)
        (legacyLift_coreBound maximum)

/-- The complete native ledger carries the size certificate through every previous test/fresh record and adaptive continuation. -/
theorem wrap_coreBound {Reader Response Value : Type} (maximum : Nat) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (work : OracleComp RegistrationNativeInterface.FullSpec Value)
    (bounded : work.AllQueriesSatisfy (InputBound maximum)) :
    (RegistrationNativeLedger.wrap crypto codec serverKid bounds work).AllQueriesSatisfy (CoreBound maximum) :=
  simulate_run_queries (RegistrationNativeLedger.handler crypto codec serverKid bounds)
    (InputBound maximum) (CoreBound maximum) work bounded
    (fun query before fits => native_ledger_coreBound maximum crypto codec serverKid bounds freshCap query before fits)
    RegistrationNativeLedger.empty

/-- A source-derived common cap covers public slices and every admitted internally sampled fresh message. -/
def payloadCap (bounds : PqxdhDeploymentInterface.FreshBounds) : Nat := max Usize.max bounds.max

/-- The literal public interface, observation projection, and full native secrecy ledger have bounded emitted plaintexts. -/
theorem public_wrap_coreBound {Reader Response Value : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value) :
    (RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (RegistrationNativeInterface.asModeO mode (RegistrationNativePlatformPublicAdapterInterface.compile mode work))).AllQueriesSatisfy
      (CoreBound (payloadCap bounds)) :=
  wrap_coreBound (payloadCap bounds) crypto codec serverKid bounds (Nat.le_max_right _ _) _
    (asModeO_bounded (payloadCap bounds) mode _
      ((RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded mode work).mono
        (fun query fits => inputBound_mono (Nat.le_max_left _ _) query fits)))

/-- Arbitrary computations satisfy the unrestricted query predicate. -/
theorem queries_true {J Value : Type} {spec : OracleSpec J} (work : OracleComp spec Value) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih => exact ⟨trivial, ih⟩

/-- Only the two ordinary record-send World requests submit message plaintext. -/
def WorldBound {n : Nat} (maximum : Nat) : (PqxdhRecordLiftInterface.WorldSpec n).Domain → Prop
  | .inr (.inr (.inl (.inl (plaintext, _)))) => plaintext.length ≤ maximum
  | .inr (.inr (.inr (_, .inl plaintext))) => plaintext.length ≤ maximum
  | _ => True

/-- The restricted source environment cannot emit an ordinary record send, regardless of its private implementation. -/
theorem effects_worldBound {n : Nat} (maximum : Nat) {Result : Type}
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Result) :
    (simulateQ PqxdhRecordLiftInterface.effectLift work).AllQueriesSatisfy (WorldBound maximum) := by
  apply simulate_queries PqxdhRecordLiftInterface.effectLift (fun _ => True) (WorldBound maximum) work (queries_true work)
  intro query _
  simp only [PqxdhRecordLiftInterface.effectLift, AllQueriesSatisfy, isQueryBound_query_iff, WorldBound]

/-- A private sampler prefix emits no record plaintext. -/
theorem coins_worldBound {n : Nat} (maximum : Nat) {Value : Type} (work : ProbComp Value) :
    (simulateQ (PqxdhRecordLiftInterface.coinLift (n := n)) work).AllQueriesSatisfy (WorldBound maximum) := by
  apply simulate_queries PqxdhRecordLiftInterface.coinLift (fun _ => True) (WorldBound maximum) work (queries_true work)
  intro query _
  simp only [PqxdhRecordLiftInterface.coinLift, AllQueriesSatisfy,
    isQueryBound_query_iff, WorldBound]

/-- Every actual native dispatcher request preserves its literal message size in the World request. -/
theorem native_worldBound {State : Type} {owners : Nat} (maximum : Nat)
    (env : RegistrationNativeEntropyInterface.Environment owners State)
    (query : RegistrationNativeInterface.Spec.Domain) (before : State)
    (bounded : CoreBound maximum query) :
    ((RegistrationNativeEntropyWorld.native env query).run before).AllQueriesSatisfy (WorldBound maximum) := by
  cases query with
  | inl coin =>
      simp only [RegistrationNativeEntropyWorld.native, StateT.run_lift, bind_pure_comp, AllQueriesSatisfy,
        isQueryBound_map_iff, PqxdhRecordLiftInterface.coinLift, isQueryBound_query_iff, WorldBound]
  | inr command =>
      cases command <;> simp only [RegistrationNativeEntropyWorld.native, StateT.run_lift, bind_pure_comp, AllQueriesSatisfy,
        isQueryBound_map_iff, isQueryBound_query_iff, PqxdhRecordLiftInterface.effectLift, WorldBound]
      all_goals first | exact bounded | exact effects_worldBound maximum _

/-- The complete actual native World program emits only plaintexts allowed by public/test/fresh source inputs. -/
theorem entropy_program_worldBound {State Value Reader Response : Type} {owners : Nat} (maximum : Nat)
    (env : RegistrationNativeEntropyInterface.Environment owners State) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (bounded : work.AllQueriesSatisfy (InputBound maximum)) :
    (RegistrationNativeEntropyWorld.program env crypto codec serverKid bounds mode work).AllQueriesSatisfy
      (WorldBound maximum) := by
  unfold RegistrationNativeEntropyWorld.program
  refine allQueriesSatisfy_bind (coins_worldBound maximum env.start) ?_
  rintro (_ | ⟨created, initial⟩)
  · trivial
  · refine allQueriesSatisfy_bind ?_ ?_
    · simp only [AllQueriesSatisfy, isQueryBound_query_iff, WorldBound]
    · exact fun _ => allQueriesSatisfy_bind
        (simulate_run_queries (RegistrationNativeEntropyWorld.native env) (CoreBound maximum) (WorldBound maximum) _
          (wrap_coreBound maximum crypto codec serverKid bounds freshCap _ (asModeO_bounded maximum mode work bounded))
          (fun query before fits => native_worldBound maximum env query before fits) initial)
        (fun _ => allQueriesSatisfy_pure _ _)

/-- The actual public source embedding and complete native World program derive their own universal plaintext-size cap. -/
theorem public_entropy_program_worldBound {State Value Reader Response : Type} {owners : Nat}
    (env : RegistrationNativeEntropyInterface.Environment owners State) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value) :
    (RegistrationNativeEntropyWorld.program env crypto codec serverKid bounds mode
      (RegistrationNativePlatformPublicAdapterInterface.compile mode work)).AllQueriesSatisfy (WorldBound (payloadCap bounds)) :=
  entropy_program_worldBound (payloadCap bounds) env crypto codec serverKid bounds (Nat.le_max_right _ _) mode _
    ((RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded mode work).mono
      (fun query fits => inputBound_mono (Nat.le_max_left _ _) query fits))

end BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.simulate_run_queries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.simulate_run_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.simulate_queries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.simulate_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.bind_queries_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.bind_queries_of_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.asModeO_bounded' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.asModeO_bounded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.inputBound_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.inputBound_mono
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.uniformBytes_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.uniformBytes_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.uniformBytes_coreBound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.uniformBytes_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.send_coreBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.send_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.secrecy_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.secrecy_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.legacyLift_coreBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.legacyLift_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.native_ledger_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.native_ledger_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.wrap_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.wrap_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.public_wrap_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.public_wrap_coreBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.queries_true' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.queries_true
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.effects_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.effects_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.coins_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.coins_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.native_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.native_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.entropy_program_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.entropy_program_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.public_entropy_program_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.public_entropy_program_worldBound
