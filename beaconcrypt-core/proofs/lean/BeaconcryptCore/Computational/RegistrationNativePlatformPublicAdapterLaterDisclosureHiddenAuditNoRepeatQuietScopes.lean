-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatCallbacks

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true

/-! Exact no-install scopes of the original Create/Bundle and quiet source callbacks. Broad World-only certificates are refined at their actual primitive leaves. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Role Slot)
open RegistrationNativeBeaconFrontend (Trusted)
namespace QuietFootprint
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (role : Role)
private abbrev Spec := RegistrationNativePlatformGenericBundle.Spec E n KemSK
private abbrev M (Value : Type) := RegistrationNativePlatformGenericBundle.M source Auxiliary
  (OracleComp (Spec (n := n) (E := E) (KemSK := KemSK))) Value

private def TrustedFree (role : Role) : (Trusted n KemSK).Domain → Prop
  | .inl query => ¬ HiddenEnv role query
  | .inr _ => True

private def Allowed (role : Role) : (Spec (n := n) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl query => TrustedFree (KemSK := KemSK) role query
  | .inr _ => True

private def Safe (role : Role) (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (Allowed (E := E) (KemSK := KemSK) role)

private theorem pure_safe (value : Value) : Safe role (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem bind_safe
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next)
    (first : Safe role work) (later : ∀ value, Safe role (next value)) : Safe role (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

private def LegacyFree (role : Role) (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (TrustedFree (KemSK := KemSK) role)

private theorem lf_pure (value : Value) : LegacyFree (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) role (pure value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem lf_bind (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Next)
    (first : LegacyFree role work) (later : ∀ value, LegacyFree role (next value)) : LegacyFree role (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

private theorem effect_free (query : (EnvEffects n).Domain) (free : ¬ HiddenEnv role query) :
    LegacyFree (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) role (RegistrationNativeBeaconFrontend.effect query) := by
  intro owners environment
  change AllQueriesSatisfy ((fun reply => ((reply, owners), environment)) <$>
    ((Trusted n KemSK).query (.inl query) : OracleComp (Trusted n KemSK) _)) (TrustedFree (KemSK := KemSK) role)
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact (allQueriesSatisfy_query_iff _ _).mpr free

private theorem modify_free (change : RegistrationNativeBeaconFrontend.State source → RegistrationNativeBeaconFrontend.State source) :
    LegacyFree (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) role (modify change) := by
  intro owners environment
  simp only [StateT.run_modify, StateT.run_pure]
  trivial

private theorem lf_simulate {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary))
    (work : OracleComp spec Value) (each : ∀ query, LegacyFree role (impl query)) :
    LegacyFree role (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact lf_pure role value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact lf_bind role _ _ (each query) ih

private theorem sample_free (work : ProbComp Value) :
    LegacyFree (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) role (RegistrationNativeBeaconFrontend.sample work) :=
  lf_simulate role _ work (fun query => effect_free role (.inl query) (by intro impossible; cases impossible))

private theorem outgoing_free (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    LegacyFree (n := n) (Auxiliary := Auxiliary) role (RegistrationNativeBeaconFrontend.outgoing setup source index owner query) := by
  classical
  rcases query with (request | request) | request
  · exact effect_free role _ (by intro impossible; cases impossible)
  · exact lf_pure role _
  · simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · exact lf_bind role _ _ (modify_free role _) (fun _ => lf_pure role _)
    · exact lf_pure role _

private theorem legacy_program (work : OracleComp (Trusted n KemSK) Value)
    (quiet : work.AllQueriesSatisfy (TrustedFree (KemSK := KemSK) role)) :
    (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := E)) work).AllQueriesSatisfy
      (Allowed (E := E) (KemSK := KemSK) role) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    cases query with
    | inl query =>
      simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.trustedLift,
        allQueriesSatisfy_query_bind_iff]
      exact ⟨conditions.1, fun reply => ih reply (conditions.2 reply)⟩
    | inr query =>
      simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.trustedLift,
        allQueriesSatisfy_query_bind_iff]
      exact ⟨trivial, fun reply => ih reply (conditions.2 reply)⟩

private theorem legacy_safe (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : LegacyFree role work) :
    Safe role (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E)) work) :=
  fun owners environment => legacy_program role _ (quiet owners environment)

private theorem writer_program (work : OracleComp (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) Value) :
    (simulateQ (RegistrationNativePlatformGenericBundle.writerLift (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (Allowed (E := E) (KemSK := KemSK) role) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformGenericBundle.writerLift,
      allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

/-- The complete actual Ready encoder uses only its stateful writer interface on every possible outcome. -/
private theorem encoder_safe (view : registration.InitView) :
    Safe role (RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E view) := by
  intro owners environment
  simp only [RegistrationNativePlatformGenericBundle.encoder, RegistrationNativePlatformGenericBundle.encoderWith,
    StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact writer_program role _


private theorem continue_safe {Input : Type} (action : RustM Input)
    (next : Input → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))))
    (later : ∀ value, Safe role (next value)) :
    Safe role (RegistrationNativePlatformBeaconPublication.continueWith action next) := by
  cases action with
  | ok value => exact later value
  | fail error | div => exact pure_safe role _

private theorem ready_safe (pending : registration.BeaconInitReady) :
    Safe role (RegistrationNativePlatformBeaconPublication.ready
      (RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E) pending) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply continue_safe role
  intro view
  exact bind_safe role _ _ (encoder_safe role view) (fun _ => pure_safe role _)

section Publication
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
local notation "outgoing" => fun query => RegistrationNativePlatformGenericBundle.liftLegacy
  (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
    (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup source index owner query)
local notation "encode" => RegistrationNativePlatformGenericBundle.encoder (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) E

private theorem hash_safe (pending : registration.BeaconInitHash) :
    Safe role (RegistrationNativePlatformBeaconPublication.fromHash outgoing encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply continue_safe role
  intro request
  apply bind_safe role _ _ (legacy_safe role _ (outgoing_free role setup index owner _))
  intro digest
  apply continue_safe role
  intro effect
  cases effect with
  | Ready selected => exact ready_safe role selected
  | _ => exact pure_safe role _

private theorem ed_safe (pending : registration.BeaconEd25519Signing) :
    Safe role (RegistrationNativePlatformBeaconPublication.fromEd outgoing encode pending) := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
  apply continue_safe role
  intro request
  apply bind_safe role _ _ (legacy_safe role _ (outgoing_free role setup index owner _))
  intro reply
  cases actual : pending.resume reply with
  | fail error | div => exact pure_safe role _
  | ok effect => cases effect with
    | Ed25519SigningRequested next => exact ed_safe next
    | HashRequested next => exact hash_safe role setup index owner next
    | _ => exact pure_safe role _
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next actual

/-- The entire actual dynamic publication controller retains only the original literal World and stateful writer capabilities, on all success and failure branches. -/
private theorem begin_safe (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    Safe role (RegistrationNativePlatformBeaconPublication.begin outgoing encode control inputs coins pin) := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply continue_safe role
  intro effect
  cases effect with
  | Ed25519SigningRequested selected => exact ed_safe role setup index owner selected
  | _ => exact pure_safe role _

private noncomputable def bundled (oneTime : PqxdhJointGapDh.ScalarBytes) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option (alloc.vec.Vec U8))) := do
  let published ← RegistrationNativePlatformBeaconPublication.begin outgoing encode
    ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
    RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
      (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
    let _ ← RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
      (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
    pure (.ok (some finished.encoded))

private theorem bundled_safe (oneTime : PqxdhJointGapDh.ScalarBytes) : Safe role (bundled (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner oneTime) := by
  unfold bundled
  apply bind_safe role _ _ (begin_safe role setup index owner _ _ _ _)
  intro published
  cases published with
  | fail error | div => exact pure_safe role _
  | ok published => cases published with
    | Err previous => exact pure_safe role _
    | Ok finished =>
      apply bind_safe role _ _ (legacy_safe role _ (modify_free role _))
      intro updated
      apply bind_safe role _ _ (legacy_safe role _ (effect_free role _ (by intro impossible; cases impossible)))
      intro advanced
      exact pure_safe role _

end Publication

/-- The actual complete dynamic Bundle retains its World and writer-only certificate, including malformed state, source signing failure and writer refusal. -/
private theorem bundle_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Safe role (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := Auxiliary) E setup source index) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  apply bind_safe role
  · intro owners environment
    simp only [StateT.run_get, StateT.run_pure]
    trivial
  · intro owners
    split
    · exact pure_safe role _
    · rename_i owner found
      cases phaseEq : owner.phase with
      | fresh =>
        apply bind_safe role _ _ (legacy_safe role _ (sample_free role _))
        intro oneTime
        convert bundled_safe role (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner oneTime using 1
        unfold bundled
        dsimp only
        congr 1
        funext published
        cases published with
        | fail error | div => rfl
        | ok published => cases published <;> rfl
      | freshWithCoins scalar =>
        simp only [pure_bind]
        convert bundled_safe role (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner scalar using 1
        unfold bundled
        congr 1
        funext published
        cases published with
        | fail error | div => rfl
        | ok published => cases published <;> rfl
      | initSent pending oneTime | established completed | aborted control =>
        exact pure_safe role _


section Interpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core QuietQuery entryCore)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {P : Type}

private theorem scope_simulate {κ A : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT (Core n source KemSK P) (OracleComp (EnvEffects n))))
    (allowed : spec.Domain → Prop)
    (each : ∀ query, allowed query → ∀ current, ((impl query).run current).IsQueryBoundP (HiddenEnv role) 0)
    (work : OracleComp spec A) (safe : work.AllQueriesSatisfy allowed) (before : Core n source KemSK P) :
    ((simulateQ impl work).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]; trivial
  | query_bind query next ih =>
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simpa only [Nat.zero_add] using isQueryBoundP_bind (each query conditions.1 before)
      (fun middle _ => ih middle.1 (conditions.2 middle.1) middle.2)

private theorem world_core_scope (query : (EnvEffects n).Domain) (free : ¬HiddenEnv role query) (before : Core n source KemSK P) :
    ((worldCore query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  change OracleComp.IsQueryBoundP (((EnvEffects n).query query : OracleComp (EnvEffects n) _) >>= fun reply => pure (reply, before)) (HiddenEnv role) 0
  simp [HiddenEnv, hiddenAttempt, isQueryBoundP_query_iff] at free ⊢
  exact free

private theorem trusted_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (query : (Trusted n KemSK).Domain) (free : TrustedFree (KemSK := KemSK) role query) (before : Core n source KemSK P) :
    ((trustedCore setup checks representation created selected pairs publicKey challenge query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  rcases query with world | (primitive | (pool | getter))
  · exact world_core_scope role world free before
  · simpa only [trustedCore, primitiveCore, StateT.run, isQueryBoundP_map_iff] using
      coins_hidden_free role ((RegistrationNativeKemBackend.serverOther setup checks representation created.seed primitive).run before.world.auxiliary)
  · cases pool with
    | create | reveal handle => exact local_hidden_free role _ before
    | decapsulate handle bytes => trivial
  · trivial

private theorem block_scope {κ A B : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT (Core n source KemSK P) (OracleComp (EnvEffects n)))) (allowed : spec.Domain → Prop)
    (each : ∀ query, allowed query → ∀ current, ((impl query).run current).IsQueryBoundP (HiddenEnv role) 0)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec source A)
    (safe : ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy allowed)
    (observe : A → B) (before : Core n source KemSK P) :
    ((coreBlock impl work observe).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simpa only [coreBlock, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
    scope_simulate role impl allowed each _ (safe before.beacons (RegistrationWorldAgreementCompiler.erase before.world)) before

private theorem create_core_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (before : Core n source KemSK P) :
    ((coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) id).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  apply block_scope role _ RegistrationNativePlatformSdkCreateFrame.Allowed _ _
    (RegistrationNativePlatformSdkCreateFrame.create_safe setup edPin mlPin keyId) id before
  intro query allowed current
  apply trusted_scope role setup checks representation created selected pairs publicKey challenge query _ current
  rcases query with (coin | capability) | primitive
  · exact fun impossible => by cases impossible
  · cases capability <;> simp only [RegistrationNativePlatformSdkCreateFrame.Allowed] at allowed
    all_goals exact fun impossible => by cases impossible
  · trivial

private theorem writer_scope (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) (before : Core n source KemSK P) :
    ((writerCore writer query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simpa only [writerCore, StateT.run, isQueryBoundP_map_iff] using coins_hidden_free role ((writer query).run before.platform)

private theorem bundle_core_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (index : Nat)
    (before : Core n source KemSK P) :
    ((coreBlock (bundleCore setup checks representation created selected pairs publicKey challenge writer)
      (RegistrationNativePlatformGenericBundle.program E setup source index)
      (fun result => do let optional ← result; pure (optional.map TranscriptAuthParts.absSlice))).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  apply block_scope role _ (Allowed role) _ _ (bundle_safe role setup index) _ before
  intro query allowed current
  cases query with
  | inl trusted => exact trusted_scope role setup checks representation created selected pairs publicKey challenge trusted allowed current
  | inr request => exact writer_scope role writer request current

private theorem state_map_scope {A B : Type}
    (work : StateT (Core n source KemSK P) (OracleComp (EnvEffects n)) A) (observe : A → B)
    (before : Core n source KemSK P) (free : (work.run before).IsQueryBoundP (HiddenEnv role) 0) :
    ((observe <$> work).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simpa only [StateT.run_map, isQueryBoundP_map_iff] using free

section QuietFinal
attribute [local irreducible] coreBlock RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program

/-- Every actual quiet callback, including constructor preflights, Init publication, failed writers and all record-refusal branches, emits no hidden-install request. The scope is derived from its literal callbacks rather than a caller-provided World-only certificate. -/
theorem quiet_hidden_attempt_free (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (free : QuietQuery query)
    (before : State n source KemSK P) :
    ((quiet setup checks representation created selected pairs publicKey challenge writer query free).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simp only [quiet, entryZoom_run, isQueryBoundP_map_iff]
  rcases query with (coin | command) | refused
  · exact world_core_scope role (.inl coin) (by intro impossible; cases impossible) (entryCore before)
  · cases command with
    | create edPin mlPin keyId =>
      cases parsedEd : PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin) with
      | none => simp only [coreQuiet, parsedEd]; trivial
      | some actualEd =>
        cases parsedMl : RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
        | none => simp only [coreQuiet, parsedEd, parsedMl]; trivial
        | some actualMl =>
          simp only [coreQuiet, parsedEd, parsedMl]
          exact state_map_scope role _ RegistrationNativeRawAdapter.resultOption (entryCore before)
            (create_core_scope role setup checks representation created selected pairs publicKey challenge actualEd actualMl keyId (entryCore before))
    | bundle index =>
      exact state_map_scope role _ RegistrationNativeRawAdapter.resultOption (entryCore before)
        (bundle_core_scope role setup checks representation created selected pairs publicKey challenge writer index (entryCore before))
    | accept raw => exact False.elim free
    | build handle application => exact False.elim free
    | finish index raw => exact False.elim free
    | hash bytes => exact world_core_scope role (.inr (.hash bytes)) (by intro impossible; cases impossible) (entryCore before)
    | hmac key message | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw => trivial
  · cases refused <;> trivial

end QuietFinal
end Interpreter
end QuietFootprint
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.QuietFootprint.quiet_hidden_attempt_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.QuietFootprint.quiet_hidden_attempt_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.QuietFootprint.quiet_hidden_attempt_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformSdkCreateFrame.create_safe, BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
