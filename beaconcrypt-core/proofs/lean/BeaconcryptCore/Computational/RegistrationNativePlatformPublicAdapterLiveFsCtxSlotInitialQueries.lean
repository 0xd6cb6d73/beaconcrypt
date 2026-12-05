-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordKind
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformPrefix

/-! The literal first-record client forwards its selected or known seal query once and records accounting from the actual returned record. A local Boolean records whether that query was reached; it contains no key, material, nonce or history journal. Full source and actual-client composition laws are separate from these executable query dispatchers. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The temporary query-reached Boolean is threaded beside the complete actual Word state. -/
abbrev QueryM := StateT Bool (ServiceM n source P KemSK)

/-- One actual seal reply supplies all tag-based accounting; component refusal leaves the complete Word unchanged. -/
noncomputable def accountSeal (material : Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) : QueryM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Option CtxRomRecord) := do
  let reply ← (StateT.lift (StateT.lift (simulateQ ctxQueries work) : ServiceM n source P KemSK (Option CtxRomRecord)) :
    QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) (Option CtxRomRecord))
  set true
  match reply with
  | none => pure none
  | some record =>
      StateT.lift (worldWork (modify fun before => afterRecordSeal material context record before) : ServiceM n source P KemSK Unit)
      StateT.lift (recordKind .seal false : ServiceM n source P KemSK Unit)
      StateT.lift (recordKind .hash false : ServiceM n source P KemSK Unit)
      pure (some record)

/-- The actual selected and known seal constructors are forwarded literally; all other query replies are forwarded without accounting changes. -/
noncomputable def queries (material : Slot) (context : CtxRecordContext) :
    QueryImpl Known.Spec (QueryM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl (.inl (.inr (.inr input))) =>
      accountSeal material context (Known.Spec.query (.inl (.inl (.inr (.inr input)))))
  | .inr ⟨key, decode, .inl (.inr (.inr input))⟩ =>
      accountSeal material context (Known.Spec.query (.inr ⟨key, decode, .inl (.inr (.inr input))⟩))
  | query => StateT.lift (StateT.lift (ctxQueries query) : ServiceM n source P KemSK _)


/-- Either actual material constructor reaches exactly the literal seal dispatcher and actual returned-record accounting. -/
theorem sealing_query (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) material context)
      (Material.sealingCall decode material context plaintext) =
      accountSeal material context (Material.sealingCall decode material context plaintext) := by
  cases material with
  | hidden nonce => simp only [Material.sealingCall, simulateQ_spec_query, queries]
  | known value => simp only [Material.sealingCall, Known.sealCall, simulateQ_spec_query, queries]

/-- The literal first-record context and opaque material supply this same closed dispatcher, without a caller query-shape certificate. -/
theorem initial_query {K : Type} (decode : RawDecoder)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Aeneas.Std.Slice Aeneas.Std.U8) :
    simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      (Material.initialSeal decode value plaintext) =
      accountSeal value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        (Material.initialSeal decode value plaintext) := by
  unfold Material.initialSeal
  exact sealing_query decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _


private theorem query_bind_apply {A B S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem query_lift_apply {A S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun result => (result, before)) <$> work := by
  change (work >>= fun result => pure (result, before)) = _
  rw [bind_pure_comp]

private theorem query_set_apply {S : Type} {m : Type → Type} [Monad m] (after before : S) :
    (set after : StateT S m Unit) before = pure ((), after) := rfl

private theorem query_pure_apply {A S : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The local Boolean normal form retains the same actual query and full reached Word updates, marking either returned seal outcome as reached. -/
theorem account_seal_run (material : Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool) :
    (accountSeal (n := n) (source := source) (P := P) (KemSK := KemSK) material context work).run seen = (do
      let reply ← (StateT.lift (simulateQ ctxQueries work) : ServiceM n source P KemSK (Option CtxRomRecord))
      match reply with
      | none => pure (none, true)
      | some record => do
          worldWork (modify fun before => afterRecordSeal material context record before)
          recordKind .seal false
          recordKind .hash false
          pure (some record, true)) := by
  change (accountSeal material context work) seen = _
  simp only [accountSeal, query_bind_apply, query_lift_apply, query_set_apply, bind_map_left, pure_bind]
  apply bind_congr
  intro reply
  cases reply <;> simp only [query_pure_apply, query_bind_apply, query_lift_apply,
    bind_map_left]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.QueryM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.QueryM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.accountSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.accountSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_seal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_seal_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.accountSeal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRecordSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.accountSeal excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_query]
