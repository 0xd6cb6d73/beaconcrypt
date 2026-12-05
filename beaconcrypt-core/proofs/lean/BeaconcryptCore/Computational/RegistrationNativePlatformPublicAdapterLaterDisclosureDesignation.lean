-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh
import BeaconcryptCore.Computational.RegistrationNativeLorStartup
import BeaconcryptCore.Computational.RegistrationNativeWeightedStartup
import BeaconcryptCore.Computational.RegistrationNativeHiddenAllocationStartup
import BeaconcryptCore.Computational.PqxdhEnvironmentForward
/-! Ideal LR fairness of the archival World client (A-FA-23).

This module discharges the Skeleton's `FairHyp` for the hidden World client `LaterDisclosureWorldInterpreter.work` at the concrete codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)`, for every route, every bound `n`, every runtime initializer and every target. Under random record keys the LR winning view of the World client has exactly half the probability of its LR eligibility view.

* `codecD_eq` and `wire_source` are definitional: the canonical build of the ledger codec is the ledger codec of the canonical wire, and the observer wire of the Skeleton is the World program's wire.
* `startW_sender`: every successful World-client startup carries the configured Server key identifier as its public sender, because the constructed Server role is the literal initialized source value (`PqxdhLiveServerConstruction.construct_origin`). `started_sender` is the same fact for every reached interpreted startup result.
* `fair_hyp`: the record view of the World client is the startup, then the KEM challenge preparation, then the post-extended gated program. Fairness passes through both binds (`RegistrationNativeLorStartup.bind_half`); a failed startup gives false on both views, and every successful one runs the gated program at the configured Server key identifier, where `LaterDisclosureGatedLor.native_lor` gives exact fairness at any reached cache, cursor and private state.

No statement of this module has a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation
open PqxdhRecordLiftInterface (coinLift)

/-! ## Codec and wire alignment -/

/-- The D5 codec of the skeleton instantiation is the codec that `WorldInterpreter.workWith` passes to the gated program. -/
theorem codecD_eq :
    CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) =
      RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) := rfl

/-- The skeleton's observer wire and the World program's wire agree. -/
theorem wire_source : RegistrationNativePlatformConcreteSource.wire = RegistrationNativeConcreteCodec.wire := rfl

/-! ## Startup sender -/

/-- Every successful World-client startup carries the configured Server key identifier as its public sender. -/
theorem startW_sender {n : Nat} {KemSK ι : Type} {base : OracleSpec ι} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    some initial ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n)
      (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId) →
    initial.public.serverKeyId = serverKeyId := by
  intro hs
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW at hs
  simp only [mem_support_bind_iff] at hs
  obtain ⟨constructed, constructedSupport, hs⟩ := hs
  have actual := PqxdhDeploymentEnvironment.support_simulateQ_subset coinLift _ constructedSupport
  split at hs
  · simp at hs
  next created hcreated =>
    have origin : (some created, constructed.2) ∈ support
        ((PqxdhLiveServerConstruction.construct setup.joint ensureInit identityIndex serverKeyId none).run ()) := by
      rw [← hcreated]
      exact actual
    obtain ⟨seed, literal, -⟩ := PqxdhLiveServerConstruction.construct_origin setup.joint ensureInit identityIndex
      serverKeyId none () constructed.2 created origin
    simp only [mem_support_bind_iff] at hs
    obtain ⟨generated, -, hs⟩ := hs
    split at hs
    · simp at hs
    · simp only [mem_support_bind_iff] at hs
      obtain ⟨-, -, initialized, -, hs⟩ := hs
      split at hs
      · rw [mem_support_pure_iff, Option.some.injEq] at hs
        subst hs
        show created.server.server.metadata.sender = serverKeyId
        rw [literal]
        rfl
      · simp at hs

/-- Every reached interpreted World-client startup result that started carries the configured Server key identifier as its public sender. -/
theorem started_sender {n : Nat} {KemSK ι S Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (service : QueryImpl (PqxdhRecordLiftProtocol.ServiceSpec n) (StateT S ProbComp))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : S)
    (result : ((Option (RegistrationNativeExperiment.Initial n KemSK source) × CborRecordWorldClient.Shell) ×
      PqxdhRecordLiftProtocol.Control n) × S)
    (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    result ∈ support (CborRawRecordOriginFlatten.interpret service codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) (KemSK := KemSK) setup
        source ensureInit identityIndex serverKeyId) shell control secret) →
    result.1.1.1 = some initial → initial.public.serverKeyId = serverKeyId := by
  intro reached started
  apply startW_sender setup source ensureInit identityIndex serverKeyId initial
  rw [← started]
  exact RegistrationNativeHiddenAllocationStartup.interpreted_support service codec route _ shell control secret result
    reached

/-! ## LR fairness of the World client -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
variable (route : RawCtxServerRouting.SenderDecoder)
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Ideal LR fairness of the random-record view of the archival World client: exactly the Skeleton's `FairHyp` as consumed by `lor_of_hops`. No premise. -/
theorem fair_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.FairHyp setup serverKeyId budget codecD route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) (KemSK := KemSK) configuration
        bounds first second budget previous ensureInit identityIndex serverKeyId)
      filter guess := by
  intro target
  rw [codecD_eq, wire_source]
  simp only [RegistrationNativeLorRecordSecurity.recordObserver, ite_true, Bool.false_eq_true, ite_false,
    RegistrationNativeRecordPackage.ctx_source, work_unfold, workWith_unfold, Functor.map_map,
    ← prEvent_eq_evalDist_singleton _ true, CborRawRecordOriginFlatten.interpret_bind]
  apply RegistrationNativeLorStartup.bind_half
  rintro ⟨⟨⟨started, shell⟩, control⟩, secret⟩ reached
  cases started with
  | none =>
    simp [CborRawRecordOriginFlatten.interpret_pure, RegistrationNativeLorEntropy.winningView,
      RegistrationNativeLorEntropy.eligibleView, RegistrationNativeRecordPackage.nativeView]
  | some initial =>
    have sender := started_sender setup source ensureInit identityIndex serverKeyId _ _ route _ _ _ _ initial reached rfl
    simp only [CborRawRecordOriginFlatten.interpret_bind]
    rw [sender]
    apply RegistrationNativeLorStartup.bind_half
    rintro ⟨⟨⟨prepared, shell'⟩, control'⟩, secret'⟩ -
    have fair := RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.native_lor setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) route
      (envOf configuration true initial target.1.val target.2.val prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      serverKeyId bounds budget
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))
      filter guess target initial.created
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) shell' control' secret'
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run,
      RegistrationNativeLorEntropy.winning, RegistrationNativeLorEntropy.eligible, Functor.map_map,
      ← prEvent_eq_evalDist_singleton _ true] using fair

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.codecD_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.codecD_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.wire_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.wire_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.startW_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.startW_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.started_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.started_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.fair_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.fair_hyp
