-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsWriterEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle
/-! The actual archival generic Init bundle preserves its concrete stateful encoder, original scalar sampler and owner-phase capability. Effect counts are composed on all three actual state coordinates, including every publication, writer and owner-phase failure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EffectKind effectKind)
variable {n : Nat} {I E KemSK P X Y : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private abbrev BundleM (n : Nat) (source : RegistrationNativeMldsa.Source) (KemSK P X : Type) :=
  RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) X

private theorem bundle_bind_effect (kind : EffectKind) (work : BundleM n source KemSK P X)
    (next : X → BundleM n source KemSK P Y) (firstCap secondCap : Nat)
    (first : ∀ owners environment before, (((work.run owners).run environment).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) firstCap)
    (second : ∀ value owners environment before, ((((next value).run owners).run environment).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) secondCap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((((work >>= next).run owners).run environment).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (firstCap + secondCap) := by
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (first owners environment before)
  intro result _
  exact second result.1.1.1 result.1.1.2 result.1.2 result.2

private abbrev BundleBound (kind : EffectKind) (work : BundleM n source KemSK P X) (cap : Nat) : Prop :=
  ∀ owners environment before, (((work.run owners).run environment).run before).IsQueryBoundP
    (fun effect => effectKind effect = kind) cap

private theorem bundle_pure_bound (kind : EffectKind) (value : X) (cap : Nat) :
    BundleBound (n := n) (source := source) (KemSK := KemSK) (P := P) kind (pure value) cap := by
  intro owners environment before
  simp only [StateT.run_pure]
  trivial

private theorem bundle_bind_zero (kind : EffectKind) (work : BundleM n source KemSK P X)
    (next : X → BundleM n source KemSK P Y) (cap : Nat)
    (first : BundleBound kind work 0) (later : ∀ value, BundleBound kind (next value) cap) :
    BundleBound kind (work >>= next) cap := by
  intro owners environment before
  simpa only [Nat.zero_add] using bundle_bind_effect kind work next 0 cap first later owners environment before

private theorem bundle_bind_tail_zero (kind : EffectKind) (work : BundleM n source KemSK P X)
    (next : X → BundleM n source KemSK P Y) (cap : Nat)
    (first : BundleBound kind work cap) (later : ∀ value, BundleBound kind (next value) 0) :
    BundleBound kind (work >>= next) cap := by
  intro owners environment before
  simpa only [Nat.add_zero] using bundle_bind_effect kind work next cap 0 first later owners environment before

/-- The actual generic Init encoder keeps both outer frontend states and its returned core platform state; only its original packet reservation contributes an Env coin fee. -/
theorem encoder_frontend_effect (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (view : registration.InitView) (kind : EffectKind) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((((RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore
        (RegistrationNativePlatformConcreteSource.writer reserve)) view).run owners).run environment).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (RegistrationNativePrimitiveCosts.coinCost qPacket kind) := by
  simp only [RegistrationNativePlatformGenericBundle.encoderWith, StateT.run_lift, bind_pure_comp,
    StateT.run_map, isQueryBoundP_map_iff]
  exact init_writer_core_effect reserve qPacket packetsBound view kind before

section Publication
variable {Encoded : Type}
variable (kind : EffectKind)
    (implementation : QueryImpl RegistrationBeaconInitExecutor.Spec (BundleM n source KemSK P))
    (encode : registration.InitView → BundleM n source KemSK P (RustM (core.option.Option Encoded)))
    (cap : Nat) (native : ∀ query, BundleBound kind (implementation query) 0)
    (encoded : ∀ view, BundleBound kind (encode view) cap)
attribute [local irreducible] registration.BeaconInitHash.resume
  registration.BeaconEd25519Signing.resume registration.begin_beacon_init

private theorem publication_continue {Input : Type} (action : RustM Input)
    (next : Input → BundleM n source KemSK P (RustM (RegistrationBeaconInitExecutor.Result Encoded)))
    (cost : Nat) (bounded : ∀ value, BundleBound kind (next value) cost) :
    BundleBound kind (RegistrationNativePlatformBeaconPublication.continueWith action next) cost := by
  cases action with
  | ok value => exact bounded value
  | fail error | div => exact bundle_pure_bound kind _ cost

include encoded in
private theorem publication_ready (pending : registration.BeaconInitReady) :
    BundleBound kind (RegistrationNativePlatformBeaconPublication.ready encode pending) cap := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply publication_continue
  intro view
  exact bundle_bind_tail_zero kind _ _ cap (encoded view) (fun _ => bundle_pure_bound kind _ 0)

include native encoded in
private theorem publication_hash (pending : registration.BeaconInitHash) :
    BundleBound kind (RegistrationNativePlatformBeaconPublication.fromHash implementation encode pending) cap := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply publication_continue
  intro request
  apply bundle_bind_zero kind _ _ cap (native _)
  intro digest
  apply publication_continue
  intro effect
  cases effect with
  | Ready selected => exact publication_ready kind encode cap encoded selected
  | _ => exact bundle_pure_bound kind _ cap

include native encoded in
private theorem publication_ed (pending : registration.BeaconEd25519Signing) :
    BundleBound kind (RegistrationNativePlatformBeaconPublication.fromEd implementation encode pending) cap := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
  apply publication_continue
  intro request
  apply bundle_bind_zero kind _ _ cap (native _)
  intro reply
  cases actual : pending.resume reply with
  | fail error | div => exact bundle_pure_bound kind _ cap
  | ok effect => cases effect with
    | Ed25519SigningRequested next => exact publication_ed next
    | HashRequested selected => exact publication_hash kind implementation encode cap native encoded selected
    | _ => exact bundle_pure_bound kind _ cap
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next actual

include native encoded in
private theorem publication_begin (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) :
    BundleBound kind (RegistrationNativePlatformBeaconPublication.begin implementation encode control inputs coins pin) cap := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply publication_continue
  intro effect
  cases effect with
  | Ed25519SigningRequested selected => exact publication_ed kind implementation encode cap native encoded selected
  | _ => exact bundle_pure_bound kind _ cap

end Publication

private theorem outgoing_frontend_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (kind : EffectKind) (nonHash : kind ≠ .hash)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    BundleBound (P := P) kind (RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
        (mlSource := source) (P := P) setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        setup source index owner query)) 0 := by
  intro owners environment before
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      setup checks representation created selected pairs publicKey challenge)
      (((RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        setup source index owner query).run owners).run environment)).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) 0
  cases query with
  | inl signing => cases signing with
    | hash request =>
      simp only [RegistrationNativeBeaconFrontend.outgoing,
        RegistrationNativeBeaconFrontend.hash, RegistrationNativeBeaconFrontend.effect, StateT.run_lift,
        bind_pure_comp, StateT.run_map, Functor.map_map, simulateQ_map, simulateQ_spec_query, isQueryBoundP_map_iff]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore]
      rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run]
      simp only [bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, effectKind]
      intro hit
      exact False.elim (nonHash hit.symm)
    | sign request payload digest =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, StateT.run_pure, simulateQ_pure]
      trivial
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · simp only [RegistrationNativeBeaconFrontend.logEd, StateT.run_bind, StateT.run_modify,
        StateT.run_pure, pure_bind, simulateQ_pure]
      trivial
    · simp only [StateT.run_pure, simulateQ_pure]; trivial

private theorem publication_frontend_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (kind : EffectKind) (nonHash : kind ≠ .hash) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    BundleBound (P := P) kind (RegistrationNativePlatformBeaconPublication.begin
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
          (mlSource := source) (P := P) setup checks representation created selected pairs publicKey challenge)
        (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
          setup source index owner query))
      (RegistrationNativePlatformGenericBundle.encoderWith
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore
          (RegistrationNativePlatformConcreteSource.writer reserve))) control inputs coins pin)
      (RegistrationNativePrimitiveCosts.coinCost qPacket kind) := by
  apply publication_begin kind _ _ (RegistrationNativePrimitiveCosts.coinCost qPacket kind)
  · exact outgoing_frontend_zero setup checks representation created selected pairs publicKey challenge kind nonHash index owner
  · intro view owners environment before
    exact encoder_frontend_effect reserve qPacket packetsBound view kind owners environment before

private theorem phase_frontend_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (kind : EffectKind) (index : Nat)
    (phase : RegistrationNativeBeaconFrontend.Phase) :
    BundleBound (P := P) kind (RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (mlSource := source) (P := P)
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) index phase)) 0 := by
  intro owners environment before
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      setup checks representation created selected pairs publicKey challenge)
      (((RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) index phase).run owners).run environment)).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) 0
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, simulateQ_pure]
  trivial

private theorem advance_frontend_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (kind : EffectKind) (owner : RegistrationNativeBeaconFrontend.Owner source) :
    BundleBound (P := P) kind (RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (mlSource := source) (P := P)
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) (.inr (.advanceOwner owner.worldOwner .initSent))))
      (RegistrationNativeCreateCosts.administrativeCost kind) := by
  intro owners environment before
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      setup checks representation created selected pairs publicKey challenge)
      (((RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) (.inr (.advanceOwner owner.worldOwner .initSent))).run owners).run environment)).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (RegistrationNativeCreateCosts.administrativeCost kind)
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, StateT.run_map,
    Functor.map_map, simulateQ_map, simulateQ_spec_query, isQueryBoundP_map_iff,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore]
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run]
  simp only [bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, effectKind]
  cases kind <;> simp [RegistrationNativeCreateCosts.administrativeCost]

private theorem sample_frontend_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (work : ProbComp X)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((((RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) work)).run owners).run environment).run before) =
      (fun value => (((value, owners), environment), before)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work := by
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      setup checks representation created selected pairs publicKey challenge)
      (((RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) work).run owners).run environment)).run before) = _
  induction work using OracleComp.inductionOn with
  | pure value =>
    simp only [RegistrationNativeBeaconFrontend.sample, simulateQ_pure, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, map_pure]
  | query_bind query next ih =>
    simp only [RegistrationNativeBeaconFrontend.sample, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      RegistrationWorldCoinCompiler.envCoin, bind_map_left, map_bind]
    apply bind_congr
    intro reply
    simpa only [RegistrationNativeBeaconFrontend.sample, RegistrationNativeBeaconFrontend.effect,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins] using ih reply

private theorem sample_frontend_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (kind : EffectKind) (work : ProbComp X)
    (count : Nat) (bounded : work.IsTotalQueryBound count) :
    BundleBound (P := P) kind (RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (mlSource := source) (P := P)
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := source)
        (Auxiliary := RegistrationServerRoleBackend.State) work)) (RegistrationNativePrimitiveCosts.coinCost count kind) := by
  intro owners environment before
  rw [sample_frontend_run, isQueryBoundP_map_iff]
  have actual := RegistrationWorldCoinCompiler.env_bound (n := n) work count bounded kind
  cases kind <;> simpa [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
    RegistrationNativePrimitiveCosts.coinCost] using actual

/-- The complete actual generic Bundle source derives its optional32 scalar bytes, one packet-reservation fee and one phase capability on every owner/phase/publication outcome. -/
theorem bundle_frontend_nonhash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (kind : EffectKind) (nonHash : kind ≠ .hash) (index : Nat) :
    BundleBound (n := n) (P := P) kind (RegistrationNativePlatformGenericBundle.bundle
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (n := n) (mlSource := source) (P := P)
        setup checks representation created selected pairs publicKey challenge) setup source
      (RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore
          (RegistrationNativePlatformConcreteSource.writer reserve))) index)
      (RegistrationNativePrimitiveCosts.coinCost 32 kind +
        (RegistrationNativePrimitiveCosts.coinCost qPacket kind + RegistrationNativeCreateCosts.administrativeCost kind)) := by
  unfold RegistrationNativePlatformGenericBundle.bundle
  apply bundle_bind_zero kind _ _ _ (by
    intro owners environment before
    simp only [StateT.run_get, StateT.run_pure]
    trivial)
  intro owners
  cases found : owners[index]? with
  | none => exact bundle_pure_bound kind _ _
  | some owner =>
    cases phase : owner.phase <;> simp only [phase]
    all_goals first
      | exact bundle_pure_bound kind _ _
      | apply bundle_bind_effect kind _ _ (RegistrationNativePrimitiveCosts.coinCost 32 kind)
          (RegistrationNativePrimitiveCosts.coinCost qPacket kind + RegistrationNativeCreateCosts.administrativeCost kind)
        · first
            | exact sample_frontend_effect setup checks representation created selected pairs publicKey challenge kind _ 32
                PqxdhJointGapDh.sampleScalar_uniform
            | exact bundle_pure_bound kind _ _
        · intro oneTime
          apply bundle_bind_effect kind _ _ (RegistrationNativePrimitiveCosts.coinCost qPacket kind)
            (RegistrationNativeCreateCosts.administrativeCost kind)
          · exact publication_frontend_effect setup checks representation created selected pairs publicKey challenge reserve
              qPacket packetsBound kind nonHash index owner _ _ _ _
          · intro published
            cases published with
            | fail error | div => exact bundle_pure_bound kind _ _
            | ok result => cases result with
              | Err previous => exact bundle_pure_bound kind _ _
              | Ok finished =>
                apply bundle_bind_zero kind _ _ _
                  (phase_frontend_zero setup checks representation created selected pairs publicKey challenge kind index _)
                intro _
                exact bundle_bind_tail_zero kind _ _ _
                  (advance_frontend_effect setup checks representation created selected pairs publicKey challenge kind owner)
                  (fun _ => bundle_pure_bound kind _ 0)

/-- The actual bundle core preserves the complete source-derived coin/admin allowance through program evaluation and owner/environment/core state reconstruction. -/
theorem bundle_core_nonhash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (kind : EffectKind) (nonHash : kind ≠ .hash) (index : Nat) (finish : RustM (Option (alloc.vec.Vec U8)) → Y)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks representation created selected pairs
        publicKey challenge (RegistrationNativePlatformConcreteSource.writer reserve))
      (RegistrationNativePlatformGenericBundle.program (n := n) E setup source index) finish).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind)
      (RegistrationNativePrimitiveCosts.coinCost 32 kind +
        (RegistrationNativePrimitiveCosts.coinCost qPacket kind + RegistrationNativeCreateCosts.administrativeCost kind)) := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock,
    StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  change ((((RegistrationNativePlatformGenericBundle.evaluate
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks representation created selected pairs
        publicKey challenge (RegistrationNativePlatformConcreteSource.writer reserve))
      (RegistrationNativePlatformGenericBundle.program (n := n) E setup source index)).run before.beacons).run
        (RegistrationWorldAgreementCompiler.erase before.world)).run before).IsQueryBoundP _ _
  rw [RegistrationNativePlatformGenericBundle.program_evaluate]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore]
  exact bundle_frontend_nonhash setup checks representation created selected pairs publicKey challenge reserve qPacket packetsBound
    kind nonHash index _ _ before

/-- The complete actual quiet Bundle callback keeps its optional scalar, one concrete packet reservation and phase capability across all source failures and entry-state restoration. -/
theorem quiet_bundle_nonhash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (kind : EffectKind) (nonHash : kind ≠ .hash) (index : Nat)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created selected pairs
      publicKey challenge (RegistrationNativePlatformConcreteSource.writer reserve) (.inl (.inr (.bundle index))) trivial).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind)
      (RegistrationNativePrimitiveCosts.coinCost 32 kind +
        (RegistrationNativePrimitiveCosts.coinCost qPacket kind + RegistrationNativeCreateCosts.administrativeCost kind)) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, isQueryBoundP_map_iff]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
    StateT.run_map, isQueryBoundP_map_iff]
  exact bundle_core_nonhash setup checks representation created selected pairs publicKey challenge reserve qPacket packetsBound
    kind nonHash index _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.encoder_frontend_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.encoder_frontend_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_frontend_nonhash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_frontend_nonhash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_core_nonhash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_core_nonhash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_bundle_nonhash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_bundle_nonhash
