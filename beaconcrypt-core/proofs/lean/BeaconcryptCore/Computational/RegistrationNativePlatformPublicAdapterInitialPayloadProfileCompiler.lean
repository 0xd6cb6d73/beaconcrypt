-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerExecution
/-! The actual initialized initial-payload source profile reaches the established canonical native profile through the constructed public monitor and literal legacy ledger erasure. Startup, public refusal, source results and external platform poststates remain on the same execution. This is operational transport, not an initial-AEAD confidentiality assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (Base State baseHandler)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor (monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult sourceAdversary nativeAdversary)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget publicTarget)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The same actual adaptive callbacks execute with the canonical ledger, while the event reads only the constructed public observation. -/
theorem event_program (publication : RegistrationNativeExperiment.Public)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) (work : OracleComp Spec A)
    (event : PublicResult A → Bool) (before : State (n := n) configuration created credential) :
    (fun result => (event (publicResult (publication, (result.1, monitor configuration created credential result.2))), result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.handler configuration created credential bit) work).run before =
    (fun result => (event (publicResult result.1.1), result.2)) <$>
      (simulateQ (baseHandler configuration created credential)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec publication.serverKeyId bounds .P
          ((fun result => (publication, result)) <$>
            RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile bit work
              (monitor configuration created credential before)))).run before.1 := by
  have projected := congrArg (Functor.map (Prod.map
      (fun result => event (publicResult (publication, result))) id))
    (RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.program_project
      configuration created credential bit work before)
  have canonical := congrArg (fun code => (simulateQ (baseHandler configuration created credential) code).run before.1)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLedger.observe_program setup.source.crypto codec publication bounds
      bit work (monitor configuration created credential before) (fun result => event (publicResult result)))
  simp only [simulateQ_map, StateT.run_map] at canonical
  simpa only [Functor.map_map, Prod.map, id_eq] using projected.trans canonical.symm


def observe (event : PublicResult A → Bool)
    (failure : RegistrationNativeExperiment.Public → Option PublicTarget → List Entry → Bool)
    (publication : RegistrationNativeExperiment.Public)
    (outcome : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) (trace : Private R) : Bool :=
  match outcome with
  | .ok (answer, _) => event ⟨publication, answer, trace.selected.map (fun receipt => publicTarget receipt.target), trace.transcript⟩
  | .fail _ | .div => failure publication (trace.selected.map (fun receipt => publicTarget receipt.target)) trace.transcript

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (event : PublicResult A → Bool)
variable (failure : RegistrationNativeExperiment.Public → Option PublicTarget → List Entry → Bool)

noncomputable def profile : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex identifier rng bit adversary
    (fun publication output => observe event failure publication output.1 output.2.2.2)

noncomputable def commonProfile : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.commonProfile (n := n) configuration objects ensureInit serverEd
    identityIndex identifier rng bit adversary (fun publication output => observe event failure publication output.1 output.2.2.2)

noncomputable def ledgerProfile : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLedgerExecution.commonProfile (n := n) configuration objects ensureInit serverEd
    identityIndex identifier rng bounds .P (sourceAdversary bit adversary)
    (fun result => event (publicResult result.1.1))

include objects serverEd in
/-- The public observation retains the frozen receipt even on terminal failure, and is obtained from the literal configured source profile. -/
theorem common_source :
    commonProfile (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bit adversary event failure =
      profile (n := n) configuration identityIndex identifier rng bit adversary event failure :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.common_source configuration objects ensureInit serverEd
    identityIndex identifier rng bit adversary (fun publication output => observe event failure publication output.1 output.2.2.2)

include objects serverEd in
/-- The constructed initialized monitor and canonical ledger use the same actual startup, callbacks and external platform poststate. -/
theorem common_ledger :
    commonProfile (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bit adversary event failure =
      ledgerProfile (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds bit adversary event := by
  funext previous
  unfold commonProfile ledgerProfile RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.commonProfile
    RegistrationNativePlatformPublicAdapterLedgerExecution.commonProfile RegistrationNativePlatformPublicAdapterLedgerExecution.work sourceAdversary
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), supported⟩
    let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator configuration.view
      configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready rfl
    let baseStart : Base (n := n) configuration ready.initial.created ready.initial.credential :=
      ⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty), stored⟩
    let start : State (n := n) configuration ready.initial.created ready.initial.credential := (baseStart, {}, none)
    have initialized := RegistrationNativePlatformPublicAdapterInitializationPhysical.physical setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter
      configuration.mlGetter previous identityIndex identifier rng packet ready rfl
    change RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration ready.initial.created ready.initial.credential
      baseStart.1 baseStart.2 = RegistrationNativePlatformPublicAdapterInitializationPhysical.initialStore world ready previous at initialized
    have emptyMonitor : monitor configuration ready.initial.created ready.initial.credential start = {} := by
      dsimp only [monitor, RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.sourceObjects,
        RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.basePhysical, start]
      rw [initialized]
      rfl
    have transported := event_program configuration ready.initial.created ready.initial.credential ready.initial.public bounds bit
      (adversary ready.initial.public) event start
    rw [emptyMonitor] at transported
    have observed := congrArg (Functor.map (fun result => (result.1, result.2.1.1.2))) transported
    simp only [Functor.map_map] at observed
    refine Eq.trans ?_ observed
    apply congrArg (fun read => read <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.handler configuration ready.initial.created
        ready.initial.credential bit) (adversary ready.initial.public)).run start)
    funext result
    dsimp only [observe, RegistrationNativePlatformPublicAdapterSourceRuntime.embed,
      RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.physical, monitor, publicResult]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.basePhysical,
      RegistrationNativePlatformPublicAdapterLedgerExecution.external]

noncomputable def nativeProfile : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLedgerExecution.nativeProfile (n := n) configuration ensureInit identityIndex identifier bounds .P
    (sourceAdversary bit adversary) (fun result => event (publicResult result.1))

noncomputable def ordinaryProfile : StateT P ProbComp Bool :=
  RegistrationNativePlatformOrdinaryExperiment.profile (n := n) setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation source ensureInit identityIndex identifier
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds .P (nativeAdversary bit adversary)
    (fun result => event (publicResult result.1))

include objects serverEd in
/-- The actual initialized source observer is the constructed canonical native observer, with no caller event or execution equality. -/
theorem source_native :
    profile (n := n) configuration identityIndex identifier rng bit adversary event failure =
      nativeProfile (n := n) configuration ensureInit identityIndex identifier bounds bit adversary event := by
  refine (common_source configuration objects ensureInit serverEd identityIndex identifier rng bit adversary event failure).symm.trans ?_
  refine (common_ledger configuration objects ensureInit serverEd identityIndex identifier rng bounds bit adversary event failure).trans ?_
  unfold ledgerProfile nativeProfile
  exact RegistrationNativePlatformPublicAdapterLedgerExecution.common_native configuration objects ensureInit serverEd
    identityIndex identifier rng bounds .P (sourceAdversary bit adversary)
    (fun result => event (publicResult result.1.1)) (fun result => event (publicResult result.1))
    (by intros; rfl)

include objects serverEd in
/-- The exact current extracted source bodies reach the existing ordinary root/material profile with the constructed monitor event. -/
theorem source_ordinary :
    profile (n := n) configuration identityIndex identifier rng bit adversary event failure =
      ordinaryProfile (n := n) configuration ensureInit identityIndex identifier bounds bit adversary event := by
  rw [source_native configuration objects ensureInit serverEd identityIndex identifier rng bounds bit adversary event failure]
  unfold nativeProfile ordinaryProfile RegistrationNativePlatformPublicAdapterLedgerExecution.nativeProfile
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_source]
  exact RegistrationNativePlatformExtractedExperiment.profile_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation source ensureInit identityIndex identifier
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds .P (nativeAdversary bit adversary)
    (fun result => event (publicResult result.1)) configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.event_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.event_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.common_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.common_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.common_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.common_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary
