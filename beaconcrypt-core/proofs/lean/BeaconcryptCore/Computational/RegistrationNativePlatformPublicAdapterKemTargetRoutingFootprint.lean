-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
/-! Encapsulation footprint of every archival typed callback. The KEM-first compiler (`ArchivalWordModeEarly.compile`) sends the KEM encapsulation queries (`KemTargetRoutingEncapsulation.Encapsulates`) of an exposed callback to the challenge channel. This module proves, on the actual archival typed handler `ArchivalRootTyped.handler`, that only the Server accept callback can issue such a query, and at most one (`handler_encapsulations`).

The accept case is `KemTargetRoutingEncapsulation.handler_accept_encapsulations`. Every callback other than accept and the Beacon finish satisfies the existing literal certificate `ArchivalWordTyped.callback_literal`, whose predicate excludes encapsulation. The Beacon finish controller (`ArchivalRootBeacon.finish` inside `ArchivalRootBeacon.beacon`) is walked here: its private KEM work is only the indexed decapsulation of the Beacon primitive layer (`RegistrationNativeKemInterface.beacon` answers an encapsulation request locally with `.None`), and its honest root requests are root-service queries. All bounds hold on every reply path, including all authentication, agreement, record and installation failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeBeaconFrontend (Trusted Owner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation (Encapsulates)

section Frontend
variable {n : Nat} {ι KemSK Auxiliary Value Result : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}

private def Sealing : (Trusted n KemSK).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

private noncomputable instance : DecidablePred (Sealing (n := n) (KemSK := KemSK)) := Classical.decPred _

private def Quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (Sealing (n := n) (KemSK := KemSK)) 0

private theorem pure_quiet (value : Value) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

private theorem bind_quiet (first : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Result)
    (initial : Quiet first) (later : ∀ value, Quiet (next value)) : Quiet (first >>= next) := by
  intro owners environment
  change (((first.run owners).run environment) >>= fun middle =>
    (((next middle.1.1).run middle.1.2).run middle.2)).IsQueryBoundP (Sealing (n := n) (KemSK := KemSK)) (0 + 0)
  exact isQueryBoundP_bind (initial owners environment) (fun middle _ => later middle.1.1 middle.1.2 middle.2)

private theorem simulate_quiet {Index : Type} (spec : OracleSpec Index)
    (implementation : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary))
    (quiet : ∀ query, Quiet (implementation query)) (work : OracleComp spec Value) :
    Quiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_quiet value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_quiet _ _ (quiet query) ih

private theorem effect_quiet (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    Quiet (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.effect query) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, isQueryBoundP_map_iff, isQueryBoundP_query_iff, Sealing]

private theorem sample_quiet (work : ProbComp Value) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.sample work) :=
  simulate_quiet unifSpec _ (fun query => effect_quiet (.inl query)) work

private theorem env_quiet (change : EnvState Auxiliary → EnvState Auxiliary) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (RegistrationNativeBeaconFrontend.updateEnv change) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.updateEnv, StateT.run_lift]

private theorem modify_quiet (change : RegistrationNativeBeaconFrontend.State source → RegistrationNativeBeaconFrontend.State source) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (modify change) := by
  intro owners environment
  simp [StateT.run_modify]

private theorem get_quiet :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) get := by
  intro owners environment
  simp [StateT.run_get]

private theorem map_quiet (project : Value → Result) (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : Quiet work) : Quiet (project <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact bind_quiet work _ quiet (fun _ => pure_quiet _)

private theorem authentication_quiet (setup : Setup base KemSK) (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.authentication setup source query) := by
  cases query with
  | hash request =>
      unfold RegistrationNativeBeaconFrontend.authentication
      exact bind_quiet _ _ (effect_quiet _) (fun _ => pure_quiet _)
  | mldsa request | ed25519 request => exact pure_quiet _

private theorem decapsulate_quiet (handle : Nat) (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext) :
    Quiet (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary)
      (RegistrationNativeBeaconFrontend.kem (.inr (.inl (.decapsulate handle ciphertext)))) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.kem, StateT.run_lift, isQueryBoundP_map_iff, isQueryBoundP_query_iff, Sealing]

private theorem primitive_quiet (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementShared.PrimitiveSpec.Domain) :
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
          simp only [RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon,
            simulateQ_map, simulateQ_spec_query]
          exact map_quiet _ _ (decapsulate_quiet owner.kemHandle _)

private theorem agreementCore_quiet (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.agreementCore setup owner oneTime query) := by
  cases query <;> first
    | exact primitive_quiet setup owner oneTime _
    | exact pure_quiet _

private theorem record_quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    Quiet (n := n) (source := source) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.record setup wire query) := by
  unfold RegistrationNativeBeaconFrontend.record
  apply bind_quiet _ _ (env_quiet _)
  intro recorded
  cases query <;> first
    | exact bind_quiet _ _ (effect_quiet _) (fun _ => pure_quiet _)
    | exact sample_quiet _

private theorem abort_quiet (owner : Owner source) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (RegistrationNativeBeaconFrontend.abort owner) :=
  bind_quiet _ _ (effect_quiet _) (fun _ => pure_quiet _)

private theorem install_quiet (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    Quiet (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (RegistrationNativePlatformBeaconFinish.install index owner completed) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  apply bind_quiet _ _ (effect_quiet _)
  intro installed
  split
  · exact bind_quiet _ _ (modify_quiet _) (fun _ => pure_quiet _)
  · exact bind_quiet _ _ (abort_quiet owner) (fun _ => pure_quiet _)

end Frontend

section Root
variable {n : Nat} {ι KemSK E Auxiliary Value Result : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "RootM" => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)

private def KemEncapsulates : (RegistrationNativeKemServerInterface.Spec n source KemSK).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

private noncomputable instance : DecidablePred (KemEncapsulates (n := n) (source := source) (KemSK := KemSK)) := Classical.decPred _

private def OldEncapsulates : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

private noncomputable instance : DecidablePred (OldEncapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) := Classical.decPred _

private theorem embed_step (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.embed (n := n) (source := source) (E := E) (KemSK := KemSK) query).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) (if OldEncapsulates query then 1 else 0) := by
  rcases query with query | (query | key) <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, isQueryBoundP_query_iff, Encapsulates, OldEncapsulates]

private theorem old_step (query : (RegistrationNativeKemServerInterface.Spec n source KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E) query).IsQueryBoundP
      (OldEncapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) (if KemEncapsulates query then 1 else 0) := by
  rcases query with query | (query | key) <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, isQueryBoundP_query_iff, KemEncapsulates, OldEncapsulates]

private theorem trusted_step (query : (Trusted n KemSK).Domain) :
    (RegistrationNativeKemBeaconCompiler.trusted (mlSource := source) query).IsQueryBoundP
      (KemEncapsulates (n := n) (source := source) (KemSK := KemSK)) (if Sealing query then 1 else 0) := by
  rcases query with query | (query | (query | key)) <;>
    simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift, isQueryBoundP_query_iff,
      KemEncapsulates, Sealing]

private theorem lower_bound {Value : Type} (work : OracleComp (Trusted n KemSK) Value)
    (quiet : work.IsQueryBoundP (Sealing (n := n) (KemSK := KemSK)) 0) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E))
        (simulateQ (RegistrationNativeKemBeaconCompiler.trusted (mlSource := source)) work))).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 :=
  RawCtxSourceOpen.simulate_bound _ _ _ _ 0
    (RawCtxSourceOpen.simulate_bound _ _ _ _ 0 (RawCtxSourceOpen.simulate_bound _ _ _ _ 0 quiet trusted_step) old_step) embed_step

private def RootQuiet (work : RootM Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0

private theorem liftOld_quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (quiet : Quiet work) :
    RootQuiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work) := by
  intro owners environment
  exact lower_bound _ (quiet owners environment)

private theorem root_pure (value : Value) : RootQuiet (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

private theorem root_bind (first : RootM Value) (next : Value → RootM Result)
    (initial : RootQuiet first) (later : ∀ value, RootQuiet (next value)) : RootQuiet (first >>= next) := by
  intro owners environment
  change (((first.run owners).run environment) >>= fun middle =>
    (((next middle.1.1).run middle.1.2).run middle.2)).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) (0 + 0)
  exact isQueryBoundP_bind (initial owners environment) (fun middle _ => later middle.1.1 middle.1.2 middle.2)

private theorem root_simulate {Index : Type} (spec : OracleSpec Index) (implementation : QueryImpl spec RootM)
    (quiet : ∀ query, RootQuiet (implementation query)) (work : OracleComp spec Value) :
    RootQuiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact root_pure value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact root_bind _ _ (quiet query) ih

private theorem agreement_quiet (setup : Setup base KemSK) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    RootQuiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
  apply root_bind _ _ (liftOld_quiet _ (env_quiet _))
  intro recorded
  cases query with
  | root request =>
      intro owners environment
      simp [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore, StateT.run_lift, isQueryBoundP_query_iff,
        Encapsulates]
  | _ => exact liftOld_quiet _ (agreementCore_quiet setup owner oneTime _)

attribute [local irreducible] RegistrationResponseExecutor.begin RegistrationAgreementExecutor.beacon RegistrationBeaconRecordExecutor.begin

private theorem abort_then (owner : Owner source) (value : Value) :
    RootQuiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) (Auxiliary := Auxiliary)
      (RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK) owner) *> (pure value : RootM Value)) := by
  rw [seqRight_eq_bind]
  exact root_bind _ _ (liftOld_quiet _ (abort_quiet owner)) (fun _ => root_pure value)

private theorem afterAuthentication_quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (accepted : registration.AuthenticatedResponse) :
    RootQuiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime accepted) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication
  apply root_bind _ _ (root_simulate _ _ (agreement_quiet setup owner oneTime) _)
  intro agreed
  cases agreed with
  | fail error => exact abort_then owner _
  | div => exact abort_then owner _
  | ok outcome =>
    cases outcome with
    | BeaconComplete completed =>
      dsimp only
      apply root_bind _ _ (liftOld_quiet _ (simulate_quiet _ _ (record_quiet setup wire) _))
      intro opened
      cases opened with
      | fail error => exact abort_then owner _
      | div => exact abort_then owner _
      | ok result =>
        cases result with
        | Err failure => exact abort_then owner _
        | Ok established => exact liftOld_quiet _ (install_quiet _ _ _)
    | _ => exact abort_then owner _

private theorem finish_quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) :
    RootQuiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary)
      setup wire index packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish
  apply root_bind _ _ (liftOld_quiet _ get_quiet)
  intro owners
  cases found : owners[index]? with
  | none => exact root_pure _
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => exact root_pure _
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div => exact root_pure _
      | ok control =>
        dsimp only
        apply root_bind _ _ (liftOld_quiet _ (modify_quiet _))
        intro changed
        apply root_bind _ _ (liftOld_quiet _ (simulate_quiet _ _ (authentication_quiet setup) _))
        intro authenticated
        cases authenticated with
        | fail error => exact abort_then owner _
        | div => exact abort_then owner _
        | ok outcome =>
          cases outcome with
          | Err failure => cases failure with
            | Rejected _ =>
              apply liftOld_quiet
              intro owners environment
              simp [RegistrationNativeBeaconFrontend.updatePhase, seqRight_eq_bind, StateT.run_modify]
            | Aborted _ => exact abort_then owner _
          | Ok response => exact afterAuthentication_quiet setup wire index owner oneTime response

private theorem beacon_quiet (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E)
      (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (quiet : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  have getQuiet : (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E))
        (RegistrationNativeKemServerInterface.get (n := n) (mlSource := source) (KemSK := KemSK)))).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
    simp [RegistrationNativeKemServerInterface.get, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, isQueryBoundP_query_iff, Encapsulates]
  apply isQueryBoundP_bind (m := 0) getQuiet
  intro before _
  apply isQueryBoundP_bind (m := 0) (quiet _ _)
  intro result _
  apply isQueryBoundP_bind (m := 0) getQuiet
  intro current _
  apply isQueryBoundP_bind (m := 0)
  · simp [RegistrationNativeKemServerInterface.put, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, isQueryBoundP_query_iff, Encapsulates]
  · intro _ _
    exact isQueryBoundP_pure _ _ _

/-- The actual archival Beacon finish callback issues no KEM encapsulation query on any reply path. -/
theorem handler_finish_encapsulations (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire
      (.inr (.finish index packet))).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 :=
  beacon_quiet _ (finish_quiet setup _ index packet)

private theorem literal_quiet (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
  have literal := RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal (n := n) (source := source) (E := E) (KemSK := KemSK)
    setup checks wire query allowed
  classical
  refine IsQueryBoundP.of_imp (p' := fun query => ¬ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal query) ?_
    ((isQueryBoundP_zero_iff _ _).2 literal)
  intro selected hit
  rcases selected with ((_ | _) | (_ | _)) | _ <;> simp_all [Encapsulates, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

/-- Whether a typed callback is a Server accept. -/
def IsAccept : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.accept _) => True
  | _ => False

noncomputable instance isAcceptDecidable : DecidablePred IsAccept := Classical.decPred _

/-- Encapsulation footprint of the actual archival typed handler: only an accept callback can issue a KEM encapsulation query, and at most one. -/
theorem handler_encapsulations (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) (if IsAccept query then 1 else 0) := by
  rcases query with coin | command
  · simpa only [IsAccept, ite_false] using literal_quiet setup checks wire (.inl coin) trivial
  · cases command with
    | accept packet => simpa only [IsAccept, ite_true] using
        RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.handler_accept_encapsulations setup checks wire packet
    | finish index packet => simpa only [IsAccept, ite_false] using handler_finish_encapsulations setup checks wire index packet
    | _ => exact IsQueryBoundP.mono (literal_quiet setup checks wire _ (by trivial)) (Nat.zero_le _)
end Root

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_finish_encapsulations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_finish_encapsulations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.isAcceptDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.isAcceptDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_encapsulations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_encapsulations
