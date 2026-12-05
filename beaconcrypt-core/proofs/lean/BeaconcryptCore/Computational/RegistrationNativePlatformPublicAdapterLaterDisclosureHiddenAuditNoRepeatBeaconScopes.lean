-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatSource

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Installation footprints of actual Beacon prefix and opening work. State-only phase/journal changes, source primitives and authentication remain in their original programs; only settlement may spend an install allowance. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Role Slot)
open RegistrationNativeBeaconFrontend (Owner M Trusted)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet OnlyWorld restrict)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
open RegistrationNativeSecretWordAtomInstallCaps (InstallEnv)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK Auxiliary P : Type}

private def TrustedInstall (role : Role) : (Trusted n KemSK).Domain → Prop
  | .inl query => InstallEnv role query
  | .inr _ => False
private instance (role : Role) : DecidablePred (TrustedInstall (n := n) (KemSK := KemSK) role) := fun query => by
  cases query <;> dsimp only [TrustedInstall] <;> infer_instance

private def FrontRole {Value : Type} (role : Role) (limit : Nat) (work : M n KemSK mlSource Auxiliary Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (TrustedInstall (KemSK := KemSK) role) limit

private theorem fr_pure {Value : Type} (role : Role) (limit : Nat) (value : Value) :
    FrontRole (n := n) (KemSK := KemSK) (mlSource := mlSource) (Auxiliary := Auxiliary) role limit (pure value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem fr_bind {Value Result : Type} (role : Role) (firstLimit laterLimit : Nat)
    (work : M n KemSK mlSource Auxiliary Value) (next : Value → M n KemSK mlSource Auxiliary Result)
    (first : FrontRole role firstLimit work) (later : ∀ value, FrontRole role laterLimit (next value)) :
    FrontRole role (firstLimit + laterLimit) (work >>= next) := by
  intro owners environment
  simp only [StateT.run_bind]
  exact isQueryBoundP_bind (first owners environment) (fun middle _ => later middle.1.1 middle.1.2 middle.2)

private theorem fr_simulate {Index Value : Type} {spec : OracleSpec Index} (role : Role)
    (impl : QueryImpl spec (M n KemSK mlSource Auxiliary))
    (leaf : ∀ query, FrontRole role 0 (impl query)) (work : OracleComp spec Value) :
    FrontRole role 0 (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact fr_pure role 0 value
  | query_bind query next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query, Nat.zero_add] using fr_bind role 0 0 _ _ (leaf query) ih

private theorem fr_effect (role : Role) (query : (EnvEffects n).Domain) (free : ¬InstallEnv role query) :
    FrontRole (KemSK := KemSK) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0
      (RegistrationNativeBeaconFrontend.effect query) := by
  intro owners environment
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, StateT.run_map,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff, TrustedInstall]
  exact fun hit => False.elim (free hit)

private theorem fr_update (role : Role) (change : RegistrationWorldAgreementCompiler.EnvState Auxiliary →
    RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    FrontRole (n := n) (KemSK := KemSK) (mlSource := mlSource) role 0 (RegistrationNativeBeaconFrontend.updateEnv change) := by
  intro owners environment
  change (pure (((), owners), change environment) : OracleComp (Trusted n KemSK) _).IsQueryBoundP (TrustedInstall (KemSK := KemSK) role) 0
  trivial

private theorem fr_phase (role : Role) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    FrontRole (n := n) (KemSK := KemSK) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0
      (RegistrationNativeBeaconFrontend.updatePhase index phase) := by
  intro owners environment
  change (pure (((), _), environment) : OracleComp (Trusted n KemSK) _).IsQueryBoundP (TrustedInstall (KemSK := KemSK) role) 0
  trivial

private theorem restrict_install_bound {Value : Type} (role : Role) (work : OracleComp (Trusted n KemSK) Value) :
    ∀ limit, work.IsQueryBoundP (TrustedInstall (KemSK := KemSK) role) limit →
      ∀ quiet : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)),
        (restrict work quiet).IsQueryBoundP (InstallEnv role) limit := by
  induction work using OracleComp.inductionOn with
  | pure value => intro limit _ quiet; trivial
  | query_bind query next ih =>
    intro limit bound quiet
    cases query with
    | inl effect =>
      have later := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
      change (OracleComp.lift ((EnvEffects n).query effect) >>= fun reply =>
        restrict (next reply) (later.2 reply)).IsQueryBoundP (InstallEnv role) limit
      rw [isQueryBoundP_query_bind_iff] at bound ⊢
      exact ⟨bound.1, fun reply => ih reply _ (bound.2 reply) (later.2 reply)⟩
    | inr privateKem => exact False.elim ((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1

private theorem route_install_bound {Value : Type} (role : Role) (slot : Option (Slot n))
    (work : OracleComp (EnvEffects n) Value) (limit : Nat) (bound : work.IsQueryBoundP (InstallEnv role) limit) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot) work).IsQueryBoundP
      (HiddenEnv role) limit := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ work limit bound
  intro query
  cases query with
  | inl coin => simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route, HiddenEnv, hiddenAttempt,
      InstallEnv, isQueryBoundP_query_iff]
  | inr capability =>
    cases capability with
    | installServer keyId binding reference =>
      cases role <;> cases reference <;> cases slot <;>
        simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute, HiddenEnv, hiddenAttempt, InstallEnv,
          isQueryBoundP_query_iff]
    | installBeacon owner shell reference =>
      cases role <;> cases reference <;> cases slot <;>
        simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute, HiddenEnv, hiddenAttempt, InstallEnv,
          isQueryBoundP_query_iff]
    | peerPresent keyId | ownerPresent owner | appendOwner sender identity phase | advanceOwner owner phase | hash bytes =>
      simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route, HiddenEnv, hiddenAttempt, InstallEnv,
        isQueryBoundP_query_iff]

private theorem frontend_role_bound {Value : Type} (role : Role) (slot : Option (Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : Quiet work) (limit : Nat) (bound : FrontRole role limit work)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot work quiet).run before).IsQueryBoundP
      (HiddenEnv role) limit := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend, StateT.run,
    isQueryBoundP_map_iff]
  exact route_install_bound role slot _ limit (restrict_install_bound role _ limit (bound _ _) (quiet _ _))


section Prefix
variable {ι : Type} {base : OracleSpec ι}

private theorem authentication_install_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    FrontRole (n := n) (Auxiliary := Auxiliary) role 0 (RegistrationNativeBeaconFrontend.authentication setup mlSource query) := by
  cases query with
  | hash request =>
    unfold RegistrationNativeBeaconFrontend.authentication RegistrationNativeBeaconFrontend.hash
    exact fr_bind role 0 0 _ _ (fr_effect role (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) (by intro impossible; cases impossible)) (fun _ => fr_pure role 0 _)
  | mldsa request => exact fr_pure role 0 _
  | ed25519 request => exact fr_pure role 0 _

private theorem prefix_install_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    FrontRole (n := n) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  exact fr_bind role 0 0 _ _ (fr_phase role index _) (fun _ =>
    fr_simulate role _ (authentication_install_free role setup) _)

private theorem rejected_install_free {Value : Type} (role : Role) (owner : Owner mlSource) (reply : Value) :
    FrontRole (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) role 0
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected RegistrationNativeBeaconFrontend.abort
  simp only [seqRight_eq_bind, bind_assoc, pure_bind]
  exact fr_bind role 0 0 _ _ (fr_effect role (.inr (.advanceOwner owner.worldOwner .aborted)) (by intro impossible; cases impossible)) (fun _ => fr_pure role 0 reply)

/-- A pre-verification rejection (c5ed42a8) only writes back the stored phase and makes no World request. -/
private theorem restored_install_free {Value : Type} (role : Role) (index : Nat) (owner : Owner mlSource) (reply : Value) :
    FrontRole (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) role 0
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored
  simp only [seqRight_eq_bind]
  exact fr_bind role 0 0 _ _ (fr_phase role index _) (fun _ => fr_pure role 0 reply)

/-- The actual active Finish prefix emits no hidden installation, for every slot route and authentication/failure outcome. The local early-Aborted phase update is retained. -/
theorem beacon_prefix_hidden_free (role : Role) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run before).IsQueryBoundP
      (HiddenEnv role) 0 := frontend_role_bound role slot _ _ 0 (prefix_install_free role setup index pending aborted packet) before

/-- Rejection preserves the original one advanceOwner request and literal reply, and never installs a hidden reference. -/
theorem beacon_rejected_hidden_free {Value : Type} (role : Role) (slot : Option (Slot n)) (owner : Owner mlSource)
    (reply : Value) (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)).run before).IsQueryBoundP
      (HiddenEnv role) 0 := frontend_role_bound role slot _ _ 0 (rejected_install_free role owner reply) before

private theorem choice_hidden_free (role : Role) (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail index owner oneTime reply).run before).IsQueryBoundP
      (HiddenEnv role) 0 := by
  cases reply with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail, StateT.run_map, isQueryBoundP_map_iff]
    exact beacon_rejected_hidden_free role none owner _ before
  | ok outcome =>
    cases outcome with
    | Err previous =>
      cases previous with
      | Rejected _ =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail, StateT.run_map, isQueryBoundP_map_iff]
        exact frontend_role_bound role none _ _ 0 (restored_install_free role index owner _) before
      | Aborted _ =>
        simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail, StateT.run_map, isQueryBoundP_map_iff]
        exact beacon_rejected_hidden_free role none owner _ before
    | Ok authenticated =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail, StateT.run_pure]
      trivial

private theorem prepare_action_hidden_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending) (action : RustM pqxdh.BeaconAborted)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((match action with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok control => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
          setup index owner oneTime pending control packet :
        StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (OracleComp (EnvEffects n)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared mlSource)).run
      before).IsQueryBoundP (HiddenEnv role) 0 := by
  cases action with
  | fail error | div => simp only [StateT.run_pure]; trivial
  | ok control =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail, StateT.run_bind]
    simpa only [Nat.zero_add] using isQueryBoundP_bind
      (beacon_prefix_hidden_free role none setup index pending control packet before)
      (fun middle _ => choice_hidden_free role index owner oneTime middle.1 middle.2)

private theorem prepare_phase_hidden_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) (owner : Owner mlSource)
    (phase : RegistrationNativeBeaconFrontend.Phase)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((match phase with
      | .initSent pending oneTime => match pending.aborted_state with
        | .fail error => pure (.finished (.fail error))
        | .div => pure (.finished .div)
        | .ok control => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
            setup index owner oneTime pending control packet
      | _ => pure (.finished (.ok none)) :
        StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (OracleComp (EnvEffects n)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared mlSource)).run
      before).IsQueryBoundP (HiddenEnv role) 0 := by
  cases phase
  case initSent pending oneTime =>
    exact prepare_action_hidden_free role setup index packet owner oneTime pending pending.aborted_state before
  all_goals simp only [StateT.run_pure]; trivial

/-- Every actual prepareTail result has zero hidden-install cost. In particular initSent with aborted_state=.ok remains the active prefix; it is not collapsed into a wrong-phase refusal. -/
theorem beacon_prepare_attempt_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run before).IsQueryBoundP
      (HiddenEnv role) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail, StateT.run_bind,
    StateT.run_get, pure_bind]
  cases found : before.beacons[index]? with
  | none => simp only [StateT.run_pure]; trivial
  | some owner => exact prepare_phase_hidden_free role setup index packet owner owner.phase before

end Prefix


private theorem simulate_install_free {Index Value : Type} {spec : OracleSpec Index} (role : Role)
    (impl : QueryImpl spec (OracleComp (EnvEffects n)))
    (leaf : ∀ query, (impl query).IsQueryBoundP (InstallEnv role) 0) (work : OracleComp spec Value) :
    (simulateQ impl work).IsQueryBoundP (InstallEnv role) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false work 0)
  exact leaf

private theorem primitive_install_free (role : Role) (crypto : Pqxdh.Crypto)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (query : RawCtxSourceOpen.NativeSpec.Domain) :
    (PqxdhDeploymentEnvironment.primFwd (n := n) crypto source query).IsQueryBoundP (InstallEnv role) 0 := by
  rcases query with kdf | (bytes | input)
  · trivial
  · simp [PqxdhDeploymentEnvironment.primFwd, PqxdhDeploymentEnvironment.request, InstallEnv]
  · trivial

private theorem shared_install_free (role : Role) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : MldsaSharedNative.Spec.Domain) :
    (RegistrationBoundSourceCompiler.sharedCompiler (n := n) source writer query).IsQueryBoundP (InstallEnv role) 0 := by
  cases query with
  | inl hash => simp [RegistrationBoundSourceCompiler.sharedCompiler, PqxdhDeploymentEnvironment.request, InstallEnv]
  | inr request => exact simulate_install_free role _ (primitive_install_free role source.crypto source) _

private theorem raw_install_free (role : Role) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RegistrationRawSealBridge.Spec.Domain) :
    (RegistrationBoundSourceCompiler.rawCompiler (n := n) source writer query).IsQueryBoundP (InstallEnv role) 0 :=
  simulate_install_free role _ (shared_install_free role source writer) _

private theorem read_install_free (role : Role) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RegistrationRawReceiveBridge.Spec.Domain) :
    (RegistrationBeaconRecordSourceProgram.read (n := n) source writer query).IsQueryBoundP (InstallEnv role) 0 :=
  simulate_install_free role _ (raw_install_free role source writer) _

private theorem fr_lift {Value : Type} (role : Role) (work : OracleComp (EnvEffects n) Value)
    (bound : work.IsQueryBoundP (InstallEnv role) 0) :
    FrontRole (KemSK := KemSK) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0 (RegistrationBeaconChargedNative.lift work) := by
  intro owners environment
  simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp, StateT.run_map,
    Functor.map_map, isQueryBoundP_map_iff]
  apply RawCtxSourceOpen.simulate_bound _ (InstallEnv role) _ work 0 bound
  intro query
  simp only [RegistrationBeaconReferenceNativeRecord.environment, isQueryBoundP_query_iff, TrustedInstall]
  intro hit
  simp only [hit, ite_true, Nat.zero_lt_one]

section Opening
variable {ι : Type} {base : OracleSpec ι}

private theorem charged_read_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRawReceiveBridge.Spec.Domain) :
    FrontRole (n := n) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0 (RegistrationBeaconChargedNative.read setup wire query) := by
  unfold RegistrationBeaconChargedNative.read RegistrationBeaconChargedNative.charge
  exact fr_bind role 0 0 _ _ (fr_update role _) (fun _ => fr_lift role _ (read_install_free role setup.source wire.frameWrite query))

private theorem charged_primitive_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RawCtxWholeOwner.PrimitiveSpec.Domain) :
    FrontRole (n := n) (mlSource := mlSource) (Auxiliary := Auxiliary) role 0
      (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read setup wire) query) :=
  fr_simulate role _ (charged_read_free role setup wire) _

private theorem opening_install_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (agreed : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) :
    FrontRole (n := n) (mlSource := mlSource) role 0
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire agreed output) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening RegistrationBeaconChargedNative.charge
  apply fr_bind role 0 0 _ _ (fr_update role _)
  intro _
  dsimp only
  split
  · exact fr_bind role 0 0 _ _ (fr_update role _) (fun _ =>
      fr_simulate role _ (charged_primitive_free role setup wire) _)
  · exact fr_simulate role _ (charged_primitive_free role setup wire) _

private theorem charged_read_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRawReceiveBridge.Spec.Domain) :
    Quiet (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) :=
  bind_quiet _ _ (updateEnv_quiet _) (fun _ => lift_quiet _)

private theorem charged_primitive_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RawCtxWholeOwner.PrimitiveSpec.Domain) :
    Quiet (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire) query) :=
  simulate_quiet _ _ (charged_read_scope setup wire) _

private theorem opening_scope (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    Quiet (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening (n := n)
      (mlSource := mlSource) setup wire agreed output) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening RegistrationBeaconChargedNative.charge
  apply bind_quiet _ _ (updateEnv_quiet _)
  intro _
  dsimp only
  split
  · exact bind_quiet _ _ (updateEnv_quiet _) (fun _ =>
      simulate_quiet _ _ (charged_primitive_scope setup wire) _)
  · exact simulate_quiet _ _ (charged_primitive_scope setup wire) _

/-- The complete actual initial and ongoing KDF charges and first-record opening issue no hidden installation. All original source parsing, optional primitive replies and writer failures are retained. -/
theorem beacon_opening_hidden_free (role : Role) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire agreed output)
      (opening_scope setup wire agreed output)).run before).IsQueryBoundP (HiddenEnv role) 0 :=
  frontend_role_bound role slot _ _ 0 (opening_install_free role setup wire agreed output) before


private theorem settle_scope (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    Quiet (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle
      (n := n) (KemSK := KemSK) index owner opened) := by
  cases opened with
  | fail error | div => exact bind_quiet _ _ (abort_quiet owner) (fun _ => pure_quiet _)
  | ok outcome =>
    cases outcome with
    | Err previous => exact bind_quiet _ _ (abort_quiet owner) (fun _ => pure_quiet _)
    | Ok completed => exact install_quiet index owner completed

private theorem settle_attempt_bound (role : Role) (slot : Option (Slot n)) (index : Nat) (owner : Owner mlSource)
    (opened : RustM RegistrationBeaconRecordExecutor.Result)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle index owner opened)
      (settle_scope index owner opened)).run before).IsQueryBoundP (HiddenEnv role)
        (if role = .beacon ∧ slot.isSome then 1 else 0) := by
  cases opened with
  | fail error => exact (beacon_rejected_hidden_free role slot owner (.fail error : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
  | div => exact (beacon_rejected_hidden_free role slot owner (.div : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
  | ok outcome =>
    cases outcome with
    | Err previous => exact (beacon_rejected_hidden_free role slot owner (.ok none : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
    | Ok completed => exact beacon_install_attempt_bound role index owner completed slot before

/-- The complete original entry-fed Beacon post spends at most its one routed Beacon-install allowance. Opening failure/divergence, absent entries, cancellation and World refusal retain their literal responses and spend no extra attempt. -/
theorem beacon_post_attempt_bound (role : Role) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail slot setup wire index owner ready output).run before).IsQueryBoundP
      (HiddenEnv role) (if role = .beacon ∧ slot.isSome then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
  cases ready with
  | fail error => exact (beacon_rejected_hidden_free role slot owner (.fail error : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
  | div => exact (beacon_rejected_hidden_free role slot owner (.div : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
  | ok ready =>
    cases ready with
    | none => exact (beacon_rejected_hidden_free role slot owner (.ok none : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
    | some beacon =>
      cases output with
      | none => exact (beacon_rejected_hidden_free role slot owner (.ok none : RustM (Option Pqxdh.Bytes)) before).mono (Nat.zero_le _)
      | some material =>
        let agreed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.descriptor beacon
        let opening := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
          (n := n) (mlSource := mlSource) setup wire agreed material
        let settle := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle
          (n := n) (KemSK := KemSK) index owner
        have oq : Quiet opening := opening_scope setup wire agreed material
        have sq : ∀ opened, Quiet (settle opened) := settle_scope index owner
        change ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot (opening >>= settle)
          (bind_quiet opening settle oq sq)).run before).IsQueryBoundP (HiddenEnv role) _
        rw [run_frontend_bind]
        have first := beacon_opening_hidden_free role slot setup wire agreed material before
        have later : ∀ middle ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend
            slot opening oq).run before),
            ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot (settle middle.1)
              (sq middle.1)).run middle.2).IsQueryBoundP (HiddenEnv role)
                (if role = .beacon ∧ slot.isSome then 1 else 0) := by
          intro middle _
          exact settle_attempt_bound role slot index owner middle.1 middle.2
        simpa only [Nat.zero_add] using isQueryBoundP_bind first later

end Opening

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prefix_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prefix_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prefix_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.authentication]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_rejected_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_rejected_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_rejected_hidden_free excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_attempt_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_attempt_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_attempt_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prefix_hidden_free]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_hidden_free includes [BeaconcryptCore.Computational.RegistrationBeaconChargedNative.read, BeaconcryptCore.Computational.PqxdhDeploymentEnvironment.primFwd]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_attempt_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_hidden_free]
