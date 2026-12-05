-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
/-! World-neutral normal forms of callback programs: the generic framework of the archival route A' (A-FA-16e).

A callback program of the later-disclosure entry layer may access its entry state `EntryCallbacksState.State` in two ways. A whole-state request (`Whole.get`, `Whole.put`) reads the complete entry state, record World included, or overwrites it wholesale. A World-neutral request of `LaterDisclosureWorldInterpreter.NeutralSpec` (`read`, `write`) reads the entry state with the record World erased, or writes an entry state while keeping the current record World. A World-external callback can serve only the second kind, because it has no access to the shared record World other than through EnvEffects requests.

`Neutralizes recordFree cb cbN` says that `cbN` is a normal form of `cb` in which every whole-state request is replaced by World-neutral requests (`free`: the normal form issues only World-neutral requests and leaf queries satisfying `recordFree`), and that the two programs have the same semantics under every interpreter whose whole-state requests and World-neutral requests are the get/put and read/write of one lens into the entry state (`same`, for an arbitrary lawful monad, an arbitrary state, an arbitrary lens and an arbitrary leaf interpreter). The closure lemmas (`neutral_pure`, `neutral_bind`, `neutral_map`, `neutral_leaf`, `neutral_simulate`, `literal_neutral`) and the two state patterns (`read_neutral` for a read whose continuation ignores the record World, `modify_neutral` for a read followed by a write of a World-preserving update) build normal forms compositionally. `normal_form` instantiates `same` at the identity lens of the entry state: the program is then equal, as a stateful computation, to its normal form under `LaterDisclosureWorldInterpreter.embedN` of the same leaf handler. No cryptographic assumption and no probability statement is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (NeutralSpec NSpec embedN NeutralQuery GetPutLaws
  withWorld worldOf eraseWorld placeholder embedN_laws withWorld_worldOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Whole-state requests -/

/-- Whole-state requests on the entry state: read the complete entry state (record World included) or overwrite it. -/
inductive Whole (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  | get
  | put (e : State n mlSource KemSK P)

/-- Replies of the whole-state requests. -/
abbrev WholeSpec : OracleSpec (Whole n mlSource KemSK P)
  | .get => State n mlSource KemSK P
  | .put _ => Unit

/-- Whole-state requests next to a callback leaf spec. -/
abbrev WSpec {κ : Type} (Leaf : OracleSpec κ) := WholeSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) + Leaf

/-- Laws of an interpreter of the whole-state requests on a state `S` with an entry-state lens: `get` returns the lens, `put` updates it. -/
structure WholeLaws {S : Type} {m : Type → Type} [Monad m]
    (impl : QueryImpl (WholeSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (lens : S → State n mlSource KemSK P) (update : S → State n mlSource KemSK P → S) : Prop where
  get : ∀ s, (impl .get).run s = pure (lens s, s)
  put : ∀ e s, (impl (.put e)).run s = pure ((), update s e)

/-- An interpreter of the whole-state requests next to a leaf interpreter. -/
def joinW {κ S : Type} {m : Type → Type} {Leaf : OracleSpec κ}
    (whole : QueryImpl (WholeSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (leaf : QueryImpl Leaf (StateT S m)) :
    QueryImpl (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) (StateT S m)
  | .inl query => whole query
  | .inr query => leaf query

/-- An interpreter of the World-neutral requests next to a leaf interpreter. -/
def joinN {κ S : Type} {m : Type → Type} {Leaf : OracleSpec κ}
    (neutral : QueryImpl (NeutralSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (leaf : QueryImpl Leaf (StateT S m)) :
    QueryImpl (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) (StateT S m)
  | .inl query => neutral query
  | .inr query => leaf query

/-! ## Single requests -/

/-- The whole-state read. -/
def getW {κ : Type} {Leaf : OracleSpec κ} :
    OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) (State n mlSource KemSK P) :=
  liftM ((WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inl .get))

/-- The whole-state write. -/
def putW {κ : Type} {Leaf : OracleSpec κ} (e : State n mlSource KemSK P) :
    OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) Unit :=
  liftM ((WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inl (.put e)))

/-- The World-neutral read. -/
def readN {κ : Type} {Leaf : OracleSpec κ} :
    OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) (State n mlSource KemSK P) :=
  liftM ((NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inl .read))

/-- The World-neutral write. -/
def writeN {κ : Type} {Leaf : OracleSpec κ} (e : State n mlSource KemSK P) :
    OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) Unit :=
  liftM ((NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inl (.write e)))

/-- A leaf query as a program with whole-state requests. -/
def liftW {κ : Type} {Leaf : OracleSpec κ} :
    QueryImpl Leaf (OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf)) := fun query =>
  liftM ((WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inr query))

/-- A leaf query as a program with World-neutral requests. -/
def liftN {κ : Type} {Leaf : OracleSpec κ} :
    QueryImpl Leaf (OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf)) := fun query =>
  liftM ((NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).query (.inr query))

/-! ## Normal forms -/

/-- `cbN` is a World-neutral normal form of `cb`: it issues only World-neutral requests and leaf queries satisfying `recordFree`, and under every lawful interpreter whose whole-state and World-neutral requests are the get/put and read/write of one entry-state lens, and every leaf interpreter, both programs are the same stateful computation. -/
structure Neutralizes {κ α : Type} {Leaf : OracleSpec κ} (recordFree : Leaf.Domain → Prop)
    (cb : OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α)
    (cbN : OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α) : Prop where
  free : cbN.AllQueriesSatisfy (NeutralQuery (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) recordFree)
  same : ∀ {S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (whole : QueryImpl (WholeSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (neutral : QueryImpl (NeutralSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (leaf : QueryImpl Leaf (StateT S m)) (lens : S → State n mlSource KemSK P) (update : S → State n mlSource KemSK P → S),
    WholeLaws whole lens update → GetPutLaws neutral lens update id →
    simulateQ (joinW whole leaf) cb = simulateQ (joinN neutral leaf) cbN

section Closure
variable {κ : Type} {Leaf : OracleSpec κ} {recordFree : Leaf.Domain → Prop}

/-- A pure program is its own normal form. -/
theorem neutral_pure {α : Type} (value : α) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) recordFree
      (pure value : OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α) (pure value) where
  free := allQueriesSatisfy_pure _ _
  same := by
    intro S m _ _ whole neutral leaf lens update _ _
    simp only [simulateQ_pure]

/-- Normal forms compose through monadic sequencing. -/
theorem neutral_bind {α β : Type}
    {cb : OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    {cbN : OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    {k : α → OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) β}
    {kN : α → OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) β}
    (first : Neutralizes recordFree cb cbN) (rest : ∀ value, Neutralizes recordFree (k value) (kN value)) :
    Neutralizes recordFree (cb >>= k) (cbN >>= kN) where
  free := allQueriesSatisfy_bind first.free fun value => (rest value).free
  same := by
    intro S m _ _ whole neutral leaf lens update wholeLaws laws
    rw [simulateQ_bind, simulateQ_bind, first.same whole neutral leaf lens update wholeLaws laws]
    exact bind_congr fun value => (rest value).same whole neutral leaf lens update wholeLaws laws

/-- Normal forms are preserved by mapping the reply. -/
theorem neutral_map {α β : Type} (f : α → β)
    {cb : OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    {cbN : OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    (first : Neutralizes recordFree cb cbN) : Neutralizes recordFree (f <$> cb) (f <$> cbN) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact neutral_bind first fun value => neutral_pure (f value)

/-- A single leaf query satisfying `recordFree` is its own normal form. -/
theorem neutral_leaf (query : Leaf.Domain) (record : recordFree query) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) recordFree (liftW query) (liftN query) where
  free := by
    unfold liftN
    exact (allQueriesSatisfy_query_iff _ _).mpr record
  same := by
    intro S m _ _ whole neutral leaf lens update _ _
    simp only [liftW, liftN, simulateQ_spec_query]
    rfl

/-- Normal forms compose through the simulation of an outer program whose every query has a normal form. -/
theorem neutral_simulate {ι' α : Type} {Outer : OracleSpec ι'}
    (cb : QueryImpl Outer (OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf)))
    (cbN : QueryImpl Outer (OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf)))
    (each : ∀ query, Neutralizes recordFree (cb query) (cbN query)) (work : OracleComp Outer α) :
    Neutralizes recordFree (simulateQ cb work) (simulateQ cbN work) where
  free := by
    induction work using OracleComp.inductionOn with
    | pure value => exact allQueriesSatisfy_pure _ _
    | query_bind query next ih =>
      simpa only [simulateQ_bind, simulateQ_spec_query] using allQueriesSatisfy_bind (each query).free ih
  same := by
    intro S m _ _ whole neutral leaf lens update wholeLaws laws
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    have handlers : (joinW whole leaf ∘ₛ cb) = (joinN neutral leaf ∘ₛ cbN) := by
      funext query
      rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      exact (each query).same whole neutral leaf lens update wholeLaws laws
    rw [handlers]

/-- A program of leaf queries only (no state request) is its own normal form when all its leaf queries satisfy `recordFree`. -/
theorem literal_neutral {α : Type} (work : OracleComp Leaf α) (noRaw : work.AllQueriesSatisfy recordFree) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) recordFree (simulateQ liftW work) (simulateQ liftN work) where
  free := by
    induction work using OracleComp.inductionOn with
    | pure value => exact allQueriesSatisfy_pure _ _
    | query_bind query next ih =>
      obtain ⟨here, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp noRaw
      simpa only [simulateQ_bind, simulateQ_spec_query] using
        allQueriesSatisfy_bind (neutral_leaf (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) query here).free
          fun reply => ih reply (later reply)
  same := by
    intro S m _ _ whole neutral leaf lens update _ _
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    have left : (joinW whole leaf ∘ₛ liftW) = leaf := by
      funext query
      rw [QueryImpl.apply_compose]
      simp only [liftW, simulateQ_spec_query]
      rfl
    have right : (joinN neutral leaf ∘ₛ liftN) = leaf := by
      funext query
      rw [QueryImpl.apply_compose]
      simp only [liftN, simulateQ_spec_query]
      rfl
    rw [left, right]

/-- A whole-state read whose continuation does not depend on the record World has the World-neutral read as normal form. -/
theorem read_neutral {α : Type} (k : State n mlSource KemSK P → OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α)
    (blind : ∀ c w, k (withWorld c w) = k c)
    (kN : State n mlSource KemSK P → OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α)
    (each : ∀ c, Neutralizes recordFree (k c) (kN c)) :
    Neutralizes recordFree (getW >>= k) (readN >>= kN) where
  free := (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun c => (each c).free⟩
  same := by
    intro S m _ _ whole neutral leaf lens update wholeLaws laws
    rw [simulateQ_bind, simulateQ_bind]
    simp only [getW, readN, simulateQ_spec_query]
    apply StateT.ext
    intro s
    rw [StateT.run_bind, StateT.run_bind]
    change (whole .get).run s >>= _ = (neutral .read).run s >>= _
    rw [wholeLaws.get, laws.read, pure_bind, pure_bind]
    change (simulateQ (joinW whole leaf) (k (lens s))).run s = (simulateQ (joinN neutral leaf) (kN (eraseWorld (lens s)))).run s
    rw [← (each (eraseWorld (lens s))).same whole neutral leaf lens update wholeLaws laws]
    change _ = (simulateQ (joinW whole leaf) (k (withWorld (lens s) placeholder))).run s
    rw [blind]

/-- A World-preserving update of the entry state recovers the entry state from its World-erased image and the kept record World. -/
private theorem restore_change (change : State n mlSource KemSK P → State n mlSource KemSK P)
    (keeps : ∀ c w, change (withWorld c w) = withWorld (change c) w) (c : State n mlSource KemSK P) :
    withWorld (change (eraseWorld c)) (worldOf c) = change c := by
  have erased := keeps c placeholder
  have kept := keeps c (worldOf c)
  rw [withWorld_worldOf] at kept
  change withWorld (change (withWorld c placeholder)) (worldOf c) = change c
  rw [erased]
  exact kept.symm

/-- A whole-state read followed by a whole-state write of a World-preserving update has the World-neutral read and write as normal form. -/
theorem modify_neutral (change : State n mlSource KemSK P → State n mlSource KemSK P)
    (keeps : ∀ c w, change (withWorld c w) = withWorld (change c) w) :
    Neutralizes recordFree
      (getW >>= fun c => putW (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (Leaf := Leaf) (change c))
      (readN >>= fun c => writeN (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (Leaf := Leaf) (change c)) where
  free := (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun _ => (allQueriesSatisfy_query_iff _ _).mpr trivial⟩
  same := by
    intro S m _ _ whole neutral leaf lens update wholeLaws laws
    rw [simulateQ_bind, simulateQ_bind]
    simp only [getW, readN, putW, writeN, simulateQ_spec_query]
    apply StateT.ext
    intro s
    rw [StateT.run_bind, StateT.run_bind]
    change (whole .get).run s >>= _ = (neutral .read).run s >>= _
    rw [wholeLaws.get, laws.read, pure_bind, pure_bind]
    change (whole (.put (change (lens s)))).run s = (neutral (.write (change (eraseWorld (lens s))))).run s
    rw [wholeLaws.put, laws.write, restore_change change keeps]
    rfl

end Closure

/-! ## The identity lens of the entry state -/

/-- The whole-state requests on the entry state itself. -/
def wholeId {m : Type → Type} [Monad m] :
    QueryImpl (WholeSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT (State n mlSource KemSK P) m)
  | .get => fun s => pure (s, s)
  | .put e => fun _ => pure ((), e)

/-- `wholeId` satisfies the whole-state laws with the identity lens. -/
theorem wholeId_laws {m : Type → Type} [Monad m] :
    WholeLaws (wholeId (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (m := m)) id (fun _ e => e) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- On the entry state itself, a program with whole-state requests is equal, as a stateful computation, to its normal form under `embedN` of the same leaf handler. -/
theorem normal_form {κ α : Type} {Leaf : OracleSpec κ} {recordFree : Leaf.Domain → Prop}
    {cb : OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    {cbN : OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) α}
    (neutral : Neutralizes recordFree cb cbN) {m : Type → Type} [Monad m] [LawfulMonad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) :
    simulateQ (joinW wholeId leaf) cb = simulateQ (embedN leaf) cbN := by
  rw [neutral.same wholeId (fun query => embedN leaf (.inl query)) leaf id (fun _ e => e) wholeId_laws (embedN_laws leaf)]
  have handlers : joinN (fun query => embedN leaf (.inl query)) leaf = embedN leaf := by
    funext query
    rcases query with query | query <;> rfl
  rw [handlers]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Whole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Whole

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WholeSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WholeSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WholeLaws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WholeLaws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.joinW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.joinW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.joinN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.joinN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.getW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.getW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.putW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.putW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.readN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.readN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.writeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.writeN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.liftW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.liftW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.liftN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.liftN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Neutralizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Neutralizes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form
