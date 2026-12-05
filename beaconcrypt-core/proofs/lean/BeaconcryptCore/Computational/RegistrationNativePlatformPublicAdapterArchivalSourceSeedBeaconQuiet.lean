-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeKemBeaconFootprint
import BeaconcryptCore.Computational.RegistrationNativeG3AuditWorldFrameProgram
/-! Actual source Beacon controllers never issue a hidden-reference installation. The syntactic audit covers all original uniform/KEM draws and local callback continuations; known kernel installation retains its original success/refusal behavior. No ideal hidden-installation profile or entropy claim is changed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet
open RegistrationNativeBeaconFrontend (M Trusted Owner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeSeedDelayFrames (ReadsSeed)
variable {n : Nat} {I KemSK Auxiliary Value Output : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Hidden : (Trusted n KemSK).Domain → Prop
  | .inl (.inr capability) => ReadsSeed capability
  | _ => False

instance : DecidablePred (Hidden (n := n) (KemSK := KemSK)) := fun query => by
  cases query with
  | inr query => exact isFalse (fun impossible => impossible)
  | inl effect => cases effect with
    | inl coin => exact isFalse (fun impossible => impossible)
    | inr capability =>
      change Decidable (ReadsSeed capability)
      cases capability <;> dsimp only [ReadsSeed]
      all_goals first
        | exact isFalse (fun impossible => impossible)
        | (rename_i ref; cases ref <;> first | exact isFalse (fun impossible => impossible) | exact isTrue trivial)

def Quiet (work : M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (Hidden (n := n) (KemSK := KemSK)) 0

theorem pure_quiet (value : Value) : Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

theorem bind_quiet (first : M n KemSK source Auxiliary Value) (next : Value → M n KemSK source Auxiliary Output)
    (initial : Quiet first) (later : ∀ value, Quiet (next value)) : Quiet (first >>= next) := by
  intro owners environment
  change ((((first.run owners).run environment) >>= fun outcome =>
    ((next outcome.1.1).run outcome.1.2).run outcome.2)).IsQueryBoundP Hidden (0 + 0)
  exact isQueryBoundP_bind (initial owners environment) (fun outcome _ => later outcome.1.1 outcome.1.2 outcome.2)

theorem simulate_quiet {Index : Type} (spec : OracleSpec Index)
    (implementation : QueryImpl spec (M n KemSK source Auxiliary))
    (quiet : ∀ query, Quiet (implementation query)) (work : OracleComp spec Value) : Quiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_quiet value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_quiet _ _ (quiet query) ih

theorem effect_quiet (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (allowed : match query with | .inr capability => ¬ReadsSeed capability | _ => True) :
    Quiet (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.effect query) := by
  intro owners environment
  cases query <;> simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, StateT.run_map,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff, Hidden, allowed]

theorem sample_quiet (work : ProbComp Value) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.sample work) :=
  simulate_quiet unifSpec _ (fun query => effect_quiet (.inl query) trivial) work

theorem kem_quiet (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.kem query) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.kem, StateT.run_lift, StateT.run_map,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff, Hidden]

theorem env_quiet (change : EnvState Auxiliary → EnvState Auxiliary) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (RegistrationNativeBeaconFrontend.updateEnv change) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.updateEnv, StateT.run_lift, StateT.run_map]

theorem modify_quiet (change : RegistrationNativeBeaconFrontend.State source → RegistrationNativeBeaconFrontend.State source) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (modify change) := by
  intro owners environment
  simp [StateT.run_modify, StateT.run_pure]

theorem get_quiet : Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) get := by
  intro owners environment
  simp [StateT.run_get, StateT.run_pure]

theorem hash_quiet (request : registration.HashRequest) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.hash request) :=
  effect_quiet _ (by simp [ReadsSeed])

/-- Every actual constructor preflight and original key draw is outside hidden seed installation. -/
theorem prepare_quiet (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (RegistrationNativeBeaconFrontend.prepare source edPin mlPin keyId) := by
  simp only [RegistrationNativeBeaconFrontend.prepare, registration.begin_server_pin]
  exact bind_quiet _ _ (sample_quiet _) (fun identity =>
    bind_quiet _ _ (sample_quiet _) (fun prekey => pure_quiet _))

theorem append_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (keyId : U64) (pin : session.ServerAuthenticationPin)
    (identity : PqxdhJointIdentity.IdentitySeed) (prekey : PqxdhJointGapDh.ScalarBytes) :
    Quiet (n := n) (Auxiliary := Auxiliary)
      (RegistrationNativeBeaconFrontend.appendBorn setup source edPin keyId pin identity prekey) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.appendBorn, RegistrationNativeBeaconFrontend.kem,
    RegistrationNativeBeaconFrontend.effect, StateT.run_bind, StateT.run_lift, StateT.run_map,
    StateT.run_get, StateT.run_set, isQueryBoundP_query_bind_iff, Hidden, ReadsSeed]

/-- The full actual constructor emits no hidden-reference installation on any branch. -/
theorem create_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  apply bind_quiet _ _ (prepare_quiet edPin mlPin keyId)
  intro prepared
  cases prepared with
  | fail error | div => exact pure_quiet _
  | ok prepared => cases prepared with
    | none => exact pure_quiet _
    | some prepared => exact append_quiet setup edPin keyId prepared.pin prepared.identity prepared.prekey

theorem outgoing_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.outgoing setup source index owner query) := by
  classical
  cases query with
  | inl query => cases query with
    | hash request => exact hash_quiet request
    | sign request payload digest => exact pure_quiet _
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · exact bind_quiet _ _ (modify_quiet _) (fun _ => pure_quiet _)
    · exact pure_quiet _

attribute [local irreducible] RegistrationBeaconInitExecutor.begin RegistrationResponseExecutor.begin
  RegistrationAgreementExecutor.beacon RegistrationBeaconRecordExecutor.begin

private noncomputable def bundled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let published ← simulateQ (RegistrationNativeBeaconFrontend.outgoing setup source index owner)
    (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
    RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime)
    let _ ← RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent))
    pure (.ok (some finished.encoded))

private theorem bundled_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    Quiet (n := n) (Auxiliary := Auxiliary) (bundled setup wire index owner oneTime) := by
  unfold bundled
  apply bind_quiet _ _ (simulate_quiet RegistrationBeaconInitExecutor.Spec _ (fun query => outgoing_quiet setup index owner query) _)
  intro published
  cases published with
  | fail error | div => exact pure_quiet _
  | ok result => cases result with
    | Err previous => exact pure_quiet _
    | Ok finished => exact bind_quiet _ _ (modify_quiet _) (fun _ =>
      bind_quiet _ _ (effect_quiet _ (by simp [ReadsSeed])) (fun _ => pure_quiet _))

/-- The literal source Bundle, including every failed publication, emits no hidden installation. -/
theorem bundle_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.bundle setup source wire index) := by
  unfold RegistrationNativeBeaconFrontend.bundle
  apply bind_quiet _ _ get_quiet
  intro owners
  cases owners[index]? with
  | none => exact pure_quiet _
  | some owner =>
    dsimp only
    cases owner.phase <;> dsimp only
    · exact bind_quiet _ _ (sample_quiet _) (fun oneTime => bundled_quiet setup wire index owner oneTime)
    · exact bind_quiet _ _ (pure_quiet _) (fun oneTime => bundled_quiet setup wire index owner oneTime)
    all_goals exact pure_quiet _

private theorem map_quiet (observe : Value → Output) (work : M n KemSK source Auxiliary Value)
    (quiet : Quiet work) : Quiet (observe <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact bind_quiet work _ quiet (fun _ => pure_quiet _)

theorem authentication_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.authentication setup source query) := by
  cases query <;> first
    | exact bind_quiet _ _ (hash_quiet _) (fun _ => pure_quiet _)
    | exact pure_quiet _

theorem primitive_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementShared.PrimitiveSpec.Domain) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.primitive setup owner oneTime query) := by
  cases query with
  | convertPublic key | convertSecret key | generate key | dh key =>
    simp only [RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon,
      RegistrationNativeKemInterface.other, simulateQ_spec_query]
    exact sample_quiet _
  | encapsulate key =>
    simp only [RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon, simulateQ_pure]
    exact pure_quiet _
  | decapsulate ciphertext =>
    cases ciphertext with
    | none =>
      simp only [RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon, simulateQ_pure]
      exact pure_quiet _
    | some ciphertext =>
      simp only [RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon, simulateQ_map, simulateQ_spec_query]
      exact map_quiet _ _ (kem_quiet _)

theorem agreement_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.agreement setup owner oneTime query) := by
  unfold RegistrationNativeBeaconFrontend.agreement
  apply bind_quiet _ _ (env_quiet _)
  intro recorded
  cases query <;> first | exact primitive_quiet setup owner oneTime _ | exact pure_quiet _

theorem record_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Spec.Domain) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.record setup wire query) := by
  unfold RegistrationNativeBeaconFrontend.record
  apply bind_quiet _ _ (env_quiet _)
  intro recorded
  cases query <;> first
    | exact bind_quiet _ _ (hash_quiet _) (fun _ => pure_quiet _)
    | exact sample_quiet _

theorem abort_quiet (owner : Owner source) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.abort owner) :=
  bind_quiet _ _ (effect_quiet _ (by simp [ReadsSeed])) (fun _ => pure_quiet _)

/-- The actual corrected install carries a known concrete kernel, retaining all copy and refusal branches. -/
theorem install_quiet (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (RegistrationNativePlatformBeaconFinish.install index owner completed) := by
  unfold RegistrationNativePlatformBeaconFinish.install
  split
  · exact pure_quiet _
  · exact pure_quiet _
  · apply bind_quiet _ _ (effect_quiet _ (by simp [ReadsSeed]))
    intro installed
    split
    · exact bind_quiet _ _ (modify_quiet _) (fun _ => pure_quiet _)
    · exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)

/-- Every corrected physical Finish branch uses only known-kernel installation. -/
theorem finish_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativePlatformBeaconFinish.finish setup source wire index packet) := by
  unfold RegistrationNativePlatformBeaconFinish.finish RegistrationNativePlatformBeaconFinish.finishWith
    RegistrationNativePlatformBeaconFinish.afterAuthenticationWith
  apply bind_quiet _ _ get_quiet
  intro owners
  repeat first
    | exact pure_quiet _
    | exact install_quiet _ _ _
    | (apply bind_quiet _ _ (modify_quiet _); intro changed)
    | (apply bind_quiet _ _ (abort_quiet _); intro aborted)
    | (apply bind_quiet _ _ (simulate_quiet RegistrationAuthenticationExecutor.Spec _ (fun query => authentication_quiet setup query) _); intro authenticated)
    | (apply bind_quiet _ _ (simulate_quiet RegistrationAgreementExecutor.Spec _ (fun query => agreement_quiet setup _ _ query) _); intro agreed)
    | (apply bind_quiet _ _ (simulate_quiet RegistrationRecordPrimitives.Spec _ (fun query => record_quiet setup wire query) _); intro opened)
    | split

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.pure_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bind_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.simulate_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.simulate_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.effect_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.effect_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.sample_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.sample_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.kem_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.kem_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.env_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.env_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.modify_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.modify_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.get_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.get_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.hash_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.hash_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.prepare_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.prepare_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.append_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.append_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.create_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.create_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.outgoing_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.outgoing_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bundle_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.bundle_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.authentication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.authentication_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.primitive_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.primitive_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.agreement_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.agreement_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.record_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.abort_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.install_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.finish_quiet
