-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialQueries

/-! The actual P-only first-record client runs through the literal full-Word query dispatcher. Its returned P commits over the reached complete Word, and local callback-reached Booleans retain the original failed-preparation seal marker and entered writer marker. These temporary Booleans contain no secret material or history journal. Source and invariant discharge remain separate from this executable embedding. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}

/-- The original allocator retains actual returned P and the unchanged local writer-reached Boolean on every Rust outcome. -/
noncomputable def platformAllocation
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) :
    RegistrationNativePlatformSourceSeal.Allocation E (StateT (P × Bool) ProbComp) := fun bytes capacity before =>
  (fun result => (result.1, (result.2, before.2))) <$> (allocation bytes capacity).run before.1

/-- An actually entered writer retains every returned P and Rust outcome while recording only that this callback was entered. -/
noncomputable def platformWriter
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8)))) :
    record_effects.RecordWriteRequest → StateT (P × Bool) ProbComp (RustM (core.option.Option (Slice U8))) :=
  fun request before => (fun result => (result.1, (result.2, true))) <$> (writer request).run before.1

/-- Final bookkeeping commits actual returned P over the reached Word and retains only the source markers of callbacks actually entered. -/
def finishClient (result : (Result K × (P × Bool)) × Bool) (reached : State n source P KemSK) :
    Result K × State n source P KemSK :=
  let committed := commitPlatform result.1.2.1 reached
  let sealed := if !result.2 && result.1.1.isSome then recordKindState .seal false committed else committed
  let written := if result.1.2.2 then recordKindState .write false sealed else sealed
  (result.1.1, written)

/-- The literal existing first-record client is executed once, with complete reached Word and actual P rejoined internally without an added mask or query. -/
noncomputable def wordClient (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    ServiceM n source P KemSK (Result K) := fun before => do
  let result ← ((simulateQ (queries value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      ((client decode (platformAllocation allocation) (platformWriter writer) value).run
        (before.1.1.platform, false))).run false).run before
  pure (finishClient result.1 result.2)


/-- The complete operational result retains both actual callback Booleans, actual returned P and the actual reached Word before final field-only bookkeeping. -/
theorem word_client_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) :
    (wordClient decode allocation writer value).run before =
      (fun result => finishClient result.1 result.2) <$>
        ((simulateQ (queries value.material
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
          ((client decode (platformAllocation allocation) (platformWriter writer) value).run
            (before.1.1.platform, false))).run false).run before := by
  simp only [wordClient, StateT.run, bind_pure_comp]

private theorem initial_kind_prefix (key : CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (kind : RegistrationWorldAgreement.RecordCall)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (recordKindState kind false before) := by
  rcases held with ⟨domain, present, native, untouched⟩
  refine ⟨domain, present, ⟨native.1, ?_⟩, untouched⟩
  exact Cache.local_post (A := List RegistrationWorldAgreement.RecordCall)
    (B := List RegistrationWorldAgreement.RecordCall) key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests (fun _ calls => calls ++ [kind]) native.2

/-- Once actual query work has established its local prefix, final P and marker bookkeeping retain that entire prefix for every returned result. -/
theorem finish_client_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (Result K × (P × Bool)) × Bool) (reached : State n source P KemSK)
    (held : PrefixInv key ctx reached) :
    PrefixInv key ctx (finishClient result reached).2 := by
  have committed := commit_platform_prefix key ctx result.1.2.1 reached held
  unfold finishClient
  dsimp only
  split <;> split
  all_goals first
    | exact initial_kind_prefix key ctx .write _ (initial_kind_prefix key ctx .seal _ committed)
    | exact initial_kind_prefix key ctx .write _ committed
    | exact initial_kind_prefix key ctx .seal _ committed
    | exact committed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.platformAllocation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.platformAllocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.platformWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.platformWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finish_client_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finish_client_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordClient includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishClient]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishClient includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commitPlatform,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKindState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordClient excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative]
