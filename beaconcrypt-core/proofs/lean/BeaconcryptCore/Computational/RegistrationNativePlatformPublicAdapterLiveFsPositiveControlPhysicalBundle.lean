-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalOwnerBirth
/-! Actual outgoing Bundle callbacks retain the complete physical roster before its original legal terminal advance. Local signing history, private draws and every reached state remain part of the same execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (OnlyWorld)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "trusted" => trustedCreateH setup checks representation created selected pairs publicKey challenge

private theorem trusted_world_safe_physical
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (EnvEffects n).Domain)
    (safe : RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query))
    (before : StateH n source P KemSK)
    (result : (EnvEffects n).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((trusted (.inl query)).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  have quiet : PhysicalRosterQuiet query := by
    cases query with
    | inl coin => trivial
    | inr capability => cases capability <;> trivial
  exact finished_effect_physical_roster cells query before result quiet supported

private theorem trusted_program_safe_physical
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (worldOnly : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (safe : work.AllQueriesSatisfy (RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK)))
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((simulateQ trusted work).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at worldOnly safe
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    cases query with
    | inl request =>
      exact (ih actual.1 (worldOnly.2 actual.1) (safe.2 actual.1) actual.2 result continued).trans
        (trusted_world_safe_physical setup checks representation created selected pairs publicKey challenge
          cells request safe.1 before actual called)
    | inr request => exact False.elim worldOnly.1

private theorem outgoing_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    RegistrationNativeBeaconPrefixSafe.Work
      (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        setup source index owner query) := by
  cases query with
  | inl request =>
    cases request with
    | hash request => exact RegistrationNativeBeaconPrefixSafe.effect_safe _ trivial
    | sign _ _ _ => exact RegistrationNativeBeaconPrefixSafe.pure_safe _
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · apply RegistrationNativeBeaconPrefixSafe.bind_safe
      · intro owners environment
        exact allQueriesSatisfy_pure _ _
      · intro unused
        exact RegistrationNativeBeaconPrefixSafe.pure_safe _
    · exact RegistrationNativeBeaconPrefixSafe.pure_safe _

/-- Every actual outgoing Bundle program keeps its physical roster through the same hash and signing-history outcomes, before the separate terminal phase advance. Both original syntax certificates are internal. -/
theorem bundle_outgoing_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (work : OracleComp RegistrationBeaconInitExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((((RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (simulateQ (RegistrationNativeBeaconFrontend.outgoing setup source index owner) work)).run owners).run environment).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  exact trusted_program_safe_physical setup checks representation created selected pairs publicKey challenge cells _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet _ _
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.outgoing_world setup index owner) work owners environment)
    (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (outgoing_safe setup index owner) work owners environment)
    before result supported

/-- The literal pure publication encoder is a full common-monad interpretation of the original Init program, including every Rust and optional callback outcome. -/
theorem bundle_publication_pure {Encoded : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (encode : registration.InitView → core.option.Option Encoded)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) :
    RegistrationNativePlatformBeaconPublication.begin
      (m := RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
          setup source index owner query))
      (fun view => pure (.ok (encode view))) control inputs coins pin =
    RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (simulateQ (RegistrationNativeBeaconFrontend.outgoing setup source index owner)
        (RegistrationBeaconInitExecutor.begin encode control inputs coins pin)) := by
  let handler : QueryImpl RegistrationBeaconInitExecutor.Spec
      (RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) := fun query =>
    RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query)
  have law := RegistrationNativePlatformBeaconPublication.begin_interpret handler
    (fun query => RegistrationBeaconInitExecutor.Spec.query query) (fun view => pure (.ok (encode view)))
    control inputs coins pin
  simp only [simulateQ_spec_query, simulateQ_pure,
    RegistrationNativePlatformBeaconPublication.begin_pure] at law
  exact law.symm.trans (RegistrationNativePlatformGenericBundle.liftLegacy_simulate trusted
    (RegistrationNativeBeaconFrontend.outgoing setup source index owner)
    (RegistrationBeaconInitExecutor.begin encode control inputs coins pin)).symm

/-- Original pure-encoded outgoing publication retains the whole physical roster from its same complete result; its original outgoing certificate is discharged internally. -/
theorem bundle_publication_physical_roster {Encoded : Type}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (encode : registration.InitView → core.option.Option Encoded)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK)
    (result : ((RustM (RegistrationBeaconInitExecutor.Result Encoded) ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((((RegistrationNativePlatformBeaconPublication.begin
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
          (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
        (fun view => pure (.ok (encode view))) control inputs coins pin).run owners).run environment).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  rw [bundle_publication_pure setup checks representation created selected pairs publicKey challenge] at supported
  exact bundle_outgoing_physical_roster setup checks representation created selected pairs publicKey challenge cells
    index owner _ owners environment before result supported

private theorem legacy_effect_run (query : (EnvEffects n).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) :
    ((((RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (RegistrationNativeBeaconFrontend.effect query)).run owners).run environment).run before) =
      (fun actual => (((actual.1, owners), environment), actual.2)) <$>
        (trusted (.inl query)).run before := by
  change ((simulateQ trusted
    ((fun reply => ((reply, owners), environment)) <$>
      liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)))).run before) = _
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]

/-- The actual trusted terminal phase callback retains its same complete H result and performs the original legal physical advance, including its administrative charge. -/
theorem trusted_advance_owner_receipt
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (previous next : InactivePhase)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (found : (physicalRosterH before)[index]? = some (.inactive previous))
    (legal : PqxdhRecordLiftWorld.LegalAdvance previous next)
    (supported : result ∈ support (simulateQ cells
      ((trusted (.inl (.inr (.advanceOwner index next)))).run before))) :
    result.1 = true ∧ physicalRosterH result.2 = (physicalRosterH before).set index (.inactive next) := by
  have changed : (effectsH (.inr (.advanceOwner index next))) before.1.1.server.world.world =
      pure (true, { chargeKindH .administrative before.1.1.server.world.world with
        owners := (physicalRosterH before).set index (.inactive next) }) :=
    physical_advance_owner_run index previous next before.1.1.server.world.world found legal
  simp only [trustedCreateH, finishNativeH, worldWorkH, nativeWorkH, StateT.run,
    Functor.map_map] at supported
  rw [changed] at supported
  simp only [map_pure, simulateQ_pure, mem_support_pure_iff] at supported
  cases supported
  exact ⟨rfl, rfl⟩

/-- A successful original pure-encoded Bundle from the actual fresh local/physical owner advances that SAME physical slot to InitSent. All pre-terminal source fields are local boundaries for the real Create prefix. -/
theorem pure_bundle_physical_initSent {Encoded : Type}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (encode : registration.InitView → core.option.Option Encoded)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) (bytes : Encoded)
    (after : (RegistrationNativeBeaconFrontend.State source × EnvH) × StateH n source P KemSK)
    (found : owners[index]? = some owner) (fresh : owner.phase = .fresh)
    (physical : (physicalRosterH before)[owner.worldOwner]? = some (.inactive .fresh))
    (supported : (((.ok (some bytes), after.1.1), after.1.2), after.2) ∈ support (simulateQ cells
      ((((RegistrationNativePlatformGenericBundle.bundle trusted setup source
        (fun view => pure (.ok (encode view))) index).run owners).run environment).run before))) :
    physicalRosterH after.2 = (physicalRosterH before).set owner.worldOwner (.inactive .initSent) := by
  simp only [RegistrationNativePlatformGenericBundle.bundle, StateT.run_bind, StateT.run_get,
    pure_bind, found, fresh] at supported
  simp only [simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨sampled, sampledSupport, published, publishedSupport, terminal⟩ := supported
  have sampledFrame := trusted_program_safe_physical setup checks representation created selected pairs publicKey challenge
    cells _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet PqxdhJointGapDh.sampleScalar owners environment)
    (RegistrationNativeBeaconPrefixSafe.sample_safe PqxdhJointGapDh.sampleScalar owners environment)
    before sampled sampledSupport
  have publishedFrame := bundle_publication_physical_roster setup checks representation created selected pairs publicKey challenge
    cells index owner encode ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey sampled.1.1.1)⟩ owner.pin
    sampled.1.1.2 sampled.1.2 sampled.2 published publishedSupport
  have prior : physicalRosterH published.2 = physicalRosterH before := publishedFrame.trans sampledFrame
  cases response : published.1.1.1 with
  | fail error =>
    simp only [response, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at terminal
    cases terminal
  | div =>
    simp only [response, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at terminal
    cases terminal
  | ok reply =>
    cases reply with
    | Err old =>
      simp only [response, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at terminal
      cases terminal
    | Ok publication =>
      simp only [response, RegistrationNativeBeaconFrontend.updatePhase,
        StateT.run_bind, StateT.run_map, simulateQ_bind, simulateQ_map, bind_pure_comp] at terminal
      obtain ⟨advanced, advancedSupport, same⟩ := OracleComp.mem_support_map_peel _ _ terminal
      have present : (physicalRosterH published.2)[owner.worldOwner]? = some (.inactive .fresh) := by
        rw [prior]
        exact physical
      rw [legacy_effect_run setup checks representation created selected pairs publicKey challenge,
        simulateQ_map] at advancedSupport
      obtain ⟨actual, actualSupport, returned⟩ := OracleComp.mem_support_map_peel _ _ advancedSupport
      have advancedFrame := trusted_advance_owner_receipt setup checks representation created selected pairs publicKey challenge
        cells owner.worldOwner .fresh .initSent published.2 actual present trivial actualSupport
      exact (congrArg (fun point => physicalRosterH point.2) same).trans
        ((congrArg (fun point => physicalRosterH point.2) returned).trans
          (advancedFrame.2.trans (congrArg (fun roster => roster.set owner.worldOwner (.inactive .initSent)) prior)))

section ConcreteWriter
local notation "writer" => RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit)
  (fun _ => pure (core.result.Result.Ok ()))

/-- The actual complete Bundle with its configured concrete writer is the original pure-encoded common-monad Bundle, followed by its same reached-state rejoin. -/
theorem concrete_bundle_run (index : Nat) (before : StateH n source Unit KemSK) :
    (bundleH setup checks representation created selected pairs publicKey challenge writer index).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
      ((((RegistrationNativePlatformGenericBundle.bundle
        (trustedCreateH (n := n) (source := source) (P := Unit) setup checks representation created selected pairs publicKey challenge)
        setup source (fun view => pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view)))) index).run
        (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world)).run
          ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [bundleH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]
  rw [RegistrationNativePlatformGenericBundle.program_evaluate]
  simp only [bundleHandlerH]
  have encoders : RegistrationNativePlatformGenericBundle.encoderWith (E := Unit)
      (m := HM (n := n) (source := source) (P := Unit) (KemSK := KemSK))
      (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      (fun query => platformWorkH (writer query)) =
      (fun view => pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view)))) :=
    funext (platform_encoder (n := n) (source := source) (KemSK := KemSK))
  rw [encoders]

/-- A successful actual concrete H Bundle advances its SAME existing physical fresh slot to InitSent. Fresh local and physical inputs remain the actual preceding Create boundary. -/
theorem concrete_bundle_physical_initSent
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before after : StateH n source Unit KemSK) (bytes : alloc.vec.Vec U8)
    (found : before.1.1.beacons[index]? = some owner) (fresh : owner.phase = .fresh)
    (physical : (physicalRosterH before)[owner.worldOwner]? = some (.inactive .fresh))
    (supported : (.ok (some bytes), after) ∈ support (simulateQ cells
      ((bundleH setup checks representation created selected pairs publicKey challenge writer index).run before))) :
    physicalRosterH after = (physicalRosterH before).set owner.worldOwner (.inactive .initSent) := by
  rw [concrete_bundle_run setup checks representation created selected pairs publicKey challenge, simulateQ_map] at supported
  obtain ⟨⟨⟨⟨reply, afterOwners⟩, afterEnv⟩, reached⟩, called, returned⟩ :=
    OracleComp.mem_support_map_peel _ _ supported
  have replyEq : reply = .ok (some bytes) := (congrArg Prod.fst returned).symm
  subst reply
  have sameAfter : after = RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
      afterOwners afterEnv reached := congrArg Prod.snd returned
  have frame := pure_bundle_physical_initSent setup checks representation created selected pairs publicKey challenge cells
    index owner (fun view => .Some (RegistrationNativeSourceWriterReadback.initVector view))
    (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world)
    ((maskNativeH before.1.1, before.1.2), before.2) bytes ((afterOwners, afterEnv), reached)
    found fresh physical called
  rw [sameAfter]
  exact (physical_roster_rejoin afterOwners afterEnv reached).trans frame

end ConcreteWriter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_outgoing_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_outgoing_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_publication_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_publication_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_publication_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_publication_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_advance_owner_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_advance_owner_receipt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.pure_bundle_physical_initSent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.pure_bundle_physical_initSent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_bundle_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_bundle_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_bundle_physical_initSent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_bundle_physical_initSent
