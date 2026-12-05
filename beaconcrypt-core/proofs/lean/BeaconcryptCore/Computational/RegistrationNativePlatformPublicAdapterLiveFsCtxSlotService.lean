-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotAmbient

/-! The actual Word callbacks combine the unchanged directional cell interface with literal selected/known CTX requests. Fixed-world cell interpretation forwards the original coins through the CTX ambient branch and keeps the complete CTX compiler state unchanged. The selected key is only an interpreter parameter in the source equations. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Actual callbacks have one directional cell channel and one literal CTX channel. -/
abbrev ServiceSpec := Spec + Known.Spec

/-- The complete native/provider/receipt/root carrier stays in the actual Word state monad. -/
abbrev ServiceM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateT (State n source P KemSK) (OracleComp ServiceSpec)

/-- A CTX call is forwarded literally, without a key or private interpreter argument. -/
def ctxQueries : QueryImpl Known.Spec (OracleComp ServiceSpec) :=
  fun query => ServiceSpec.query (.inr query)

/-- Existing directional cell programs retain their original cell queries and actual uniform draws. -/
def cellQueries : QueryImpl (Spec + unifSpec) (OracleComp ServiceSpec)
  | .inl query => ServiceSpec.query (.inl query)
  | .inr query => simulateQ ctxQueries (Known.coin query)

/-- Source-only fixed-world cell replies retain the original sampler through the same ambient branch. -/
noncomputable def cellSource (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) : QueryImpl Spec (OracleComp Known.Spec) :=
  fun query => simulateQ Known.coin (implementation crypto world stop direction ordinal query)

/-- The fixed-world interpreter evaluates only cell replies and leaves every literal CTX request untouched. -/
noncomputable def evaluateCells (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) :
    QueryImpl ServiceSpec (OracleComp Known.Spec) :=
  QueryImpl.add (cellSource crypto world stop direction ordinal) (QueryImpl.id' Known.Spec)

/-- Complete adaptive CTX programs cross the cell layer by exact computation equality. -/
theorem evaluate_ctx (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type} (work : OracleComp Known.Spec A) :
    simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ ctxQueries work) = work := by
  have same : evaluateCells crypto world stop direction ordinal ∘ₛ ctxQueries = QueryImpl.id' Known.Spec := by
    funext query
    change simulateQ (evaluateCells crypto world stop direction ordinal) (ServiceSpec.query (.inr query)) = _
    exact simulateQ_spec_query _ _
  rw [← QueryImpl.simulateQ_compose, same, simulateQ_id']

/-- Complete cell/coin programs retain the literal original fixed-world sampler, without new randomness. -/
theorem evaluate_cells (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type}
    (work : OracleComp (Spec + unifSpec) A) :
    simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ cellQueries work) =
      simulateQ Known.coin (simulateQ (implementation crypto world stop direction ordinal + CellService.coins) work) := by
  have same : evaluateCells crypto world stop direction ordinal ∘ₛ cellQueries =
      Known.coin ∘ₛ (implementation crypto world stop direction ordinal + CellService.coins) := by
    funext query
    cases query with
    | inl query =>
        change simulateQ (evaluateCells crypto world stop direction ordinal) (ServiceSpec.query (.inl query)) =
          simulateQ Known.coin (implementation crypto world stop direction ordinal query)
        exact simulateQ_spec_query _ _
    | inr query =>
        change simulateQ (evaluateCells crypto world stop direction ordinal)
          (simulateQ ctxQueries (Known.coin query)) = simulateQ Known.coin (unifSpec.query query)
        rw [evaluate_ctx, simulateQ_spec_query]
  rw [← QueryImpl.simulateQ_compose, same, QueryImpl.simulateQ_compose]

/-- Original cell/coin work preserves the entire actual CTX compiler state in either mode. -/
theorem source_cells (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type}
    (work : OracleComp (Spec + unifSpec) A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ cellQueries work))).run before =
      (fun value => (value, before)) <$>
        simulateQ (implementation crypto world stop direction ordinal + CellService.coins) work := by
  rw [evaluate_cells, Known.coin_program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_cells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellSource,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
