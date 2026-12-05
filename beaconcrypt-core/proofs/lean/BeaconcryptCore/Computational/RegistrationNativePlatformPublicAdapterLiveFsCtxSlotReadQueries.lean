-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotReads

/-! Actual handle and material disclosure callbacks retain the original policy order and full Word state. Every root or chain query keeps the original stop. The sole extra stop is the frozen rule for a present hidden skipped-material slot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)

/-- Opaque roots and directional chain handles use the unchanged actual cell reveal queries. -/
noncomputable def emitHandle {source : RegistrationNativeMldsa.Source} {KemSK : Type} (handle : Handle) :
    OracleComp (Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  match handle with
  | .known chain => pure (.value (some (.chain chain)))
  | .root => do
      let reply ← (Spec + unifSpec).query (.inl .revealRoot)
      match reply with
      | .stopped => pure .stopped
      | .value root => pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain root))))
  | .lineage direction index => do
      let reply ← (Spec + unifSpec).query (.inl (.reveal direction index))
      match reply with
      | .stopped => pure .stopped
      | .value chain => pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain chain))))

/-- Every actual root and chain read has the same reply at the original directional stop. -/
theorem emit_handle_source {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (target : Nat) (handle : Handle) :
    simulateQ (implementation crypto world stop direction target + CellService.coins)
      (emitHandle (source := source) (KemSK := KemSK) handle) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.emitHandleH handle) := by
  cases handle <;> simp only [emitHandle,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.emitHandleH,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inl,
    implementation, CellService.impl, pure_bind]
  all_goals split_ifs <;> simp only [simulateQ_pure]

/-- The actual public Get callback masks the current native state and preserves all old receipts. -/
noncomputable def viewQuery {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    StateT (State n source P KemSK) (OracleComp (Spec + unifSpec))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Handle) := fun before =>
  let current := maskNative before.1.1
  pure (view current, ((current, before.1.2), before.2))

/-- The complete actual Get reply and state agree, with no incoming uniform-counter condition. -/
theorem view_query_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (target : Nat)
    (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    Prod.map id (projectState (CellService.keyAt crypto world (direction, target)) cache) <$>
      simulateQ (implementation crypto world stop direction target + CellService.coins) (viewQuery.run before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewQueryH.run
        (projectState (CellService.keyAt crypto world (direction, target)) cache before)) := by
  simp only [viewQuery, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewQueryH,
    StateT.run, simulateQ_pure, map_pure, Prod.map_def, id_eq, projectState, projectWord]
  rw [← mask_native_source, view_source]

/-- The original read branches run after policy, with only actual hidden skipped material withheld. -/
noncomputable def readAfterPolicy {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P) :
    OracleComp (Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  if policy target transcript before request then pure .policy else
  match request with
  | .identity .server => pure (.value (some (.identity created.seed)))
  | .mldsa .server => pure (.value (some (.mldsa credential.secret)))
  | .identity (.beacon index) => pure (.value ((before.beacons[index]?).map fun owner => .identity owner.identitySeed))
  | .mldsa (.beacon _) => pure (.value none)
  | .beacon index .kem => pure (.kem (kemOf before index))
  | .beacon index field => pure (.value ((before.beacons[index]?).bind fun owner =>
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
        (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK) field owner))
  | .tokenRoot handle => match (before.server.sessions[handle]?).join with
      | none => pure (.value none)
      | some ready => emitHandle (before.roots ready.reference)
  | .tokenInput handle => pure (.value ((before.server.sessions[handle]?).join.map fun ready =>
      .rootInput ready.agreement.pending.root_key_input))
  | .sendChain owner => match kernel owner before with
      | none => pure (.value none)
      | some current => emitHandle
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle current.send_chain)
  | .receiveChain owner => match kernel owner before with
      | none => pure (.value none)
      | some current => emitHandle
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle current.receive_chain)
  | .skipped owner sequence => match kernel owner before with
      | none => pure (.value none)
      | some current => pure (emitSlot (skipped current sequence))

/-- The actual hidden-read predicate checks constructors after policy and owner lookup. -/
noncomputable def withheld {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P) : Bool :=
  if policy target transcript before request then false else
  match request with
  | .skipped owner sequence => match kernel owner before with
      | none => false
      | some current => match skipped current sequence with
          | .Some (.hidden _) => true
          | _ => false
  | _ => false

/-- Before an actual hidden skipped-material read, the complete read callback has the original source reply. -/
theorem read_unwithheld_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P)
    (unwithheld : withheld target transcript request before = false) :
    simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
      (readAfterPolicy (KemSK := KemSK) created credential target transcript request before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH created credential target transcript
        request (projectNative key cache before)) := by
  simp only [readAfterPolicy, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH,
    policy_source]
  by_cases blocked : policy target transcript before request = true
  · simp only [blocked, ite_true, simulateQ_pure]
  · simp only [blocked, Bool.false_eq_true, ite_false]
    cases request with
    | identity owner => cases owner <;> rfl
    | mldsa owner => cases owner <;> rfl
    | beacon index field => cases field <;> rfl
    | tokenInput handle => rfl
    | tokenRoot handle =>
        dsimp only [projectNative]
        cases found : (before.server.sessions[handle]?).join with
        | none => rfl
        | some ready => exact emit_handle_source crypto world stop direction ordinal (before.roots ready.reference)
    | sendChain owner =>
        dsimp only
        rw [kernel_source]
        cases found : kernel owner before with
        | none => rfl
        | some current =>
            exact emit_handle_source crypto world stop direction ordinal
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle current.send_chain)
    | receiveChain owner =>
        dsimp only
        rw [kernel_source]
        cases found : kernel owner before with
        | none => rfl
        | some current =>
            exact emit_handle_source crypto world stop direction ordinal
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle current.receive_chain)
    | skipped owner sequence =>
        dsimp only
        rw [kernel_source]
        simp only [withheld, blocked, Bool.false_eq_true, ite_false] at unwithheld
        cases found : kernel owner before with
        | none => rfl
        | some current =>
            simp only [Option.map_some, Option.bind_some, skipped_source]
            cases cached : skipped current sequence with
            | none => rfl
            | some material => cases material with
              | known material => rfl
              | hidden nonce => simp only [found, cached, Bool.true_eq_false] at unwithheld

/-- The first withheld read stops the slot callback while the original source discloses exactly the selected material key. -/
theorem read_withheld_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P)
    (stopped : withheld target transcript request before = true) :
    ∃ nonce : PqxdhFullSecretInputKdf.NonceOutput,
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        (readAfterPolicy (KemSK := KemSK) created credential target transcript request before) = pure .stopped ∧
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH (KemSK := KemSK) created credential target transcript
          request (projectNative key cache before)) =
        pure (materialReply (.Some (RawCtxSelectedMessageKey.interpret key (.hidden nonce)))) := by
  by_cases blocked : policy target transcript before request = true
  · simp only [withheld, blocked, ite_true, Bool.false_eq_true] at stopped
  · simp only [withheld, blocked, Bool.false_eq_true, ite_false] at stopped
    cases request <;> simp only at stopped
    all_goals try contradiction
    case skipped owner sequence =>
      cases found : kernel owner before with
      | none => simp only [found, Bool.false_eq_true] at stopped
      | some current =>
          rw [found] at stopped
          cases cached : skipped current sequence with
          | none => simp only [cached, Bool.false_eq_true] at stopped
          | some material => cases material with
            | known material => simp only [cached, Bool.false_eq_true] at stopped
            | hidden nonce =>
                refine ⟨nonce, ?_, ?_⟩
                · simp only [readAfterPolicy, blocked, Bool.false_eq_true, ite_false, found, cached, simulateQ_pure]
                  rfl
                · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH,
                    policy_source, blocked, Bool.false_eq_true, ite_false, kernel_source, found,
                    Option.map_some, Option.bind_some, skipped_source, cached, simulateQ_pure]
                  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitHandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emitHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_handle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_handle_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.viewQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.viewQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withheld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withheld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_unwithheld_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_unwithheld_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_withheld_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_withheld_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_unwithheld_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.emit_handle_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readAfterPolicy excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
