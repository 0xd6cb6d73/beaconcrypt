-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
/-! Source constructor and Init-publication work cannot observe applications retained inside earlier established owners. These operational frame laws retain the complete environment and underlying platform/oracle computation. Actual owner updates preserve every field except the named completed-application quotient. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (phase nativeOwner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {source : RegistrationNativeMldsa.Source} {Auxiliary A B : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

abbrev Owners (source : RegistrationNativeMldsa.Source) := RegistrationNativeBeaconFrontend.State source
abbrev M (source : RegistrationNativeMldsa.Source) (Auxiliary : Type) (m : Type → Type) :=
  RegistrationNativePlatformGenericBundle.M source Auxiliary m

def project (before : Owners source) : Owners source := before.map nativeOwner

def observe (result : (A × Owners source) × EnvState Auxiliary) : (A × Owners source) × EnvState Auxiliary :=
  ((result.1.1, project result.1.2), result.2)

def Frame (work : M source Auxiliary m A) : Prop := ∀ owners env,
  observe <$> (work.run owners).run env = (work.run (project owners)).run env

private theorem map_apply {S X Y : Type} {q : Type → Type} [Monad q] [LawfulMonad q]
    (f : X → Y) (work : StateT S q X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem lift_apply {S X : Type} {q : Type → Type} [Monad q] [LawfulMonad q]
    (work : q X) (before : S) :
    (StateT.lift work : StateT S q X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- A fixed native result retains the exact projected owner table and environment. -/
theorem pure_frame (value : A) : Frame (pure value : M source Auxiliary m A) := by
  intro owners env
  simp only [StateT.run_pure, map_pure]
  rfl

/-- Stateful source sequencing preserves the quotient when each actual reached continuation has its operational frame law. -/
theorem bind_frame (work : M source Auxiliary m A) (next : A → M source Auxiliary m B)
    (first : Frame work) (later : ∀ value, Frame (next value)) : Frame (work >>= next) := by
  intro owners env
  simp only [StateT.run, StateT.monad_bind_def, StateT.bind, map_bind]
  trans ((work.run owners).run env >>= fun result => ((next result.1.1).run (project result.1.2)).run result.2)
  · apply bind_congr
    intro result
    exact later result.1.1 result.1.2 result.2
  · have transported := congrArg (fun action => action >>= fun result => ((next result.1.1).run result.1.2).run result.2) (first owners env)
    simpa only [bind_map_left, observe, StateT.run] using transported

/-- Arbitrary actual environment/platform work has no owner-state lens and retains all its original effects. -/
theorem lift_frame (work : StateT (EnvState Auxiliary) m A) : Frame (StateT.lift work : M source Auxiliary m A) := by
  intro owners env
  simp only [lift_apply, StateT.run, map_apply, Functor.map_map, observe, Prod.map, id_eq]
  rfl

/-- A concrete owner update commutes with this source quotient when its actual table transformer does. -/
theorem modify_frame (change : Owners source → Owners source)
    (commutes : ∀ owners, project (change owners) = change (project owners)) :
    Frame (modify change : M source Auxiliary m Unit) := by
  intro owners env
  simp only [StateT.run_modify, StateT.run_pure, map_pure, observe, commutes]

/-- The source Ed signing history update never reads or changes a completed application. -/
theorem log_ed_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (index : Nat) (message : Pqxdh.Bytes) (signature : PqxdhEd25519EufCma.Ed25519Signature) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.logEd (Auxiliary := Auxiliary) (mldsaSource := source) index message signature)) := by
  have translated : RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.logEd (Auxiliary := Auxiliary) (mldsaSource := source) index message signature) =
      (modify (fun owners : Owners source => match owners[index]? with
        | none => owners
        | some current => owners.set index { current with edHistory := current.edHistory ++ [.signed message signature] }) :
        M source Auxiliary m Unit) := by
    funext owners env
    rfl
  rw [translated]
  apply modify_frame
  intro owners
  unfold project
  simp only [List.getElem?_map]
  cases found : owners[index]? with
  | none => simp only [Option.map_none]
  | some current => simp only [Option.map_some, List.map_set, nativeOwner]

/-- Actual source computations whose owner/environment executions have the proved quotient law. -/
structure Stable (source : RegistrationNativeMldsa.Source) (Auxiliary : Type) (m : Type → Type) [Monad m] (A : Type) where
  run : M source Auxiliary m A
  framed : Frame run

namespace Stable

omit [LawfulMonad m] in
theorem ext {left right : Stable source Auxiliary m A} (same : left.run = right.run) : left = right := by
  cases left
  cases right
  cases same
  rfl

instance : Monad (Stable source Auxiliary m) where
  pure value := ⟨pure value, pure_frame value⟩
  bind work next := ⟨work.run >>= fun value => (next value).run,
    bind_frame work.run (fun value => (next value).run) work.framed (fun value => (next value).framed)⟩

instance : LawfulMonad (Stable source Auxiliary m) := LawfulMonad.mk' (Stable source Auxiliary m)
  (by
    intro A work
    apply ext
    change (work.run >>= pure) = work.run
    exact bind_pure _)
  (by
    intros
    apply ext
    exact pure_bind _ _)
  (by
    intros
    apply ext
    exact bind_assoc _ _ _)

end Stable

private theorem forget_hom : Cslib.IsMonadHom (Stable source Auxiliary m) (M source Auxiliary m)
    (fun {X} (work : Stable source Auxiliary m X) => work.run) :=
  .mk' (fun _ => rfl) (fun _ _ => rfl)

/-- The complete literal Init publication controller inherits the actual Ed/hash/encoder frame laws through every Core resume and failure. -/
theorem publication_frame {Encoded : Type}
    (handler : QueryImpl RegistrationBeaconInitExecutor.Spec (M source Auxiliary m))
    (encode : registration.InitView → M source Auxiliary m (RustM (core.option.Option Encoded)))
    (handlerFrame : ∀ query, Frame (handler query)) (encoderFrame : ∀ view, Frame (encode view))
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    Frame (RegistrationNativePlatformBeaconPublication.begin handler encode control inputs coins pin) := by
  let framedHandler : QueryImpl RegistrationBeaconInitExecutor.Spec (Stable source Auxiliary m) :=
    fun query => ⟨handler query, handlerFrame query⟩
  let framedEncoder : registration.InitView → Stable source Auxiliary m (RustM (core.option.Option Encoded)) :=
    fun view => ⟨encode view, encoderFrame view⟩
  have actual := (RegistrationNativePlatformBeaconPublication.begin framedHandler framedEncoder control inputs coins pin).framed
  rw [RegistrationNativePlatformBeaconMap.begin forget_hom] at actual
  exact actual

/-- Every actual oracle branch composes through the unchanged free source query tree. -/
theorem simulate_frame {I : Type} {spec : OracleSpec I}
    (handler : QueryImpl spec (M source Auxiliary m)) (work : OracleComp spec A)
    (framed : ∀ query, Frame (handler query)) : Frame (simulateQ handler work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_frame _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_frame _ _ (framed query) ih

/-- Interpreting the actual legacy native leaves preserves its source owner frame and every underlying platform/environment effect. -/
theorem legacy_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A) (framed : Frame work) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation work) := by
  intro owners env
  have actual := congrArg (simulateQ implementation) (framed owners env)
  simpa only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run, simulateQ_map] using actual

/-- A literal source native environment request has no access to the retained owner application. -/
theorem effect_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.effect (mldsaSource := source) (Auxiliary := Auxiliary) query)) := by
  apply legacy_frame implementation
  exact lift_frame _

/-- Source randomness retains every original query while leaving earlier owner applications unobserved. -/
theorem sample_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m) (work : ProbComp A) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.sample (mldsaSource := source) (Auxiliary := Auxiliary) work)) := by
  unfold RegistrationNativeBeaconFrontend.sample
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_simulate]
  exact simulate_frame _ work (fun coin => effect_frame implementation (.inl coin))

/-- Actual native metadata changes retain the complete same environment and do not read the owner application field. -/
theorem environment_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (change : EnvState Auxiliary → EnvState Auxiliary) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.updateEnv (mldsaSource := source) change)) := by
  apply legacy_frame implementation
  exact lift_frame _

/-- Native Ed signing and hashes use only literal credential and pin fields, preserving earlier application storage under the actual source update operations. -/
theorem outgoing_frame {n : Nat} {KemSK I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.outgoing (Auxiliary := Auxiliary) setup source index owner query)) := by
  rcases query with request | request
  · cases request with
    | hash request =>
      dsimp only [RegistrationNativeBeaconFrontend.outgoing, RegistrationNativeBeaconFrontend.hash]
      exact effect_frame implementation _
    | sign request payload digest =>
      dsimp only [RegistrationNativeBeaconFrontend.outgoing]
      rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
      exact pure_frame _
  · dsimp only [RegistrationNativeBeaconFrontend.outgoing]
    split_ifs with same
    · rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
      exact bind_frame _ _ (log_ed_frame implementation index _ _) (fun _ => by
        rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
        exact pure_frame _)
    · rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
      exact pure_frame _

/-- The literal constructor preflight and ordinary key generation never inspect the earlier completed-application storage. -/
theorem prepare_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.prepare (Auxiliary := Auxiliary) source edPin mlPin keyId)) := by
  unfold RegistrationNativeBeaconFrontend.prepare
  cases selected : registration.begin_server_pin ⟨edPin, keyId⟩ mlPin with
  | fail error | div =>
    rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
    exact pure_frame _
  | ok pin =>
    rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
    apply bind_frame _ _ (sample_frame implementation _)
    intro identity
    rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
    exact bind_frame _ _ (sample_frame implementation _) (fun prekey => by
      rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
      exact pure_frame _)

/-- The literal indexed-KEM capability is independent of the owner application storage and keeps all underlying source effects. -/
theorem kem_frame {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.kem (mldsaSource := source) (Auxiliary := Auxiliary) query)) := by
  apply legacy_frame implementation
  exact lift_frame _

private def append (fresh : RegistrationNativeBeaconFrontend.Owner source) : M source Auxiliary m (RustM (Option Nat)) := do
  let owners ← get
  set (owners ++ [fresh])
  pure (.ok (some owners.length))

private theorem append_frame (fresh : RegistrationNativeBeaconFrontend.Owner source) (fixed : nativeOwner fresh = fresh) :
    Frame (append (Auxiliary := Auxiliary) (m := m) fresh) := by
  intro owners env
  simp only [append, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, map_pure,
    observe, project, List.map_append, List.map_cons, List.map_nil, fixed, List.length_map]

private theorem legacy_append {n : Nat} {KemSK : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (fresh : RegistrationNativeBeaconFrontend.Owner source) :
    RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (append (Auxiliary := Auxiliary) (m := OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) fresh) =
      append (m := m) fresh := by
  have get_source : RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (Owners source)) =
      (get : M source Auxiliary m (Owners source)) := by
    funext owners env
    exact simulateQ_pure _ _
  have set_source (next : Owners source) : RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (set next : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Unit) =
      (set next : M source Auxiliary m Unit) := by
    funext owners env
    exact simulateQ_pure _ _
  unfold append
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind, get_source]
  congr 1
  funext owners
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind, set_source]
  congr 1

/-- Actual constructor completion appends its fresh owner after the original KEM and World allocation replies, with the same owner handle and full metadata. -/
theorem append_born_frame {n : Nat} {KemSK I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (edPin : Std.Array U8 32#usize) (keyId : U64)
    (pin : session.ServerAuthenticationPin)
    (identity : PqxdhJointIdentity.IdentitySeed) (prekey : PqxdhJointGapDh.ScalarBytes) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.appendBorn (Auxiliary := Auxiliary) setup source edPin keyId pin identity prekey)) := by
  dsimp only [RegistrationNativeBeaconFrontend.appendBorn]
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
  apply bind_frame _ _ (kem_frame implementation _)
  intro born
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
  apply bind_frame _ _ (effect_frame implementation _)
  intro worldOwner
  change Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
    (append ⟨pin, identity, prekey, PqxdhRootTableInitialization.rootArray (setup.dh.publicKey prekey),
      born.1, born.2, worldOwner, .fresh, []⟩))
  rw [legacy_append]
  exact append_frame _ rfl

/-- Every literal native constructor branch, including all preflight/key-generation failures, preserves the completed-application quotient and the original owner index. -/
theorem create_frame {n : Nat} {KemSK I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.create (Auxiliary := Auxiliary) setup source edPin mlPin keyId)) := by
  unfold RegistrationNativeBeaconFrontend.create
  rw [RegistrationNativePlatformGenericBundle.liftLegacy_bind]
  apply bind_frame _ _ (prepare_frame implementation edPin mlPin keyId)
  intro prepared
  cases prepared with
  | fail error | div =>
    rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
    exact pure_frame _
  | ok optional => cases optional with
    | none =>
      rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure]
      exact pure_frame _
    | some prepared => exact append_born_frame implementation setup edPin keyId prepared.pin prepared.identity prepared.prekey

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.pure_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.pure_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.bind_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.bind_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.lift_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.lift_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.modify_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.modify_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.log_ed_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.log_ed_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.Stable.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.Stable.ext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.publication_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.publication_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.simulate_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.simulate_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.legacy_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.legacy_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.effect_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.effect_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.sample_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.sample_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.environment_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.environment_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.outgoing_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.outgoing_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.prepare_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.prepare_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.kem_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.kem_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.append_born_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.append_born_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.create_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.create_frame
