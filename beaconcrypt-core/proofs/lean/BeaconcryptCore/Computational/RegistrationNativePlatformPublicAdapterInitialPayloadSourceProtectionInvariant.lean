-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Every actual historical root record retains a universal source/public-prekey protection law at its own original raw Accept occurrence. The invariant retains all older roots and permits arbitrary later callbacks and disclosures; it neither assumes a selected protected input nor strengthens public eligibility. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin
  RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

local notation "collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation

local notation "wire" => RegistrationNativeConcreteCodec.wire

private def Guard (root : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root RootState) : Prop :=
  ∀ raw packet scalar,
    root.callback = some (.inl (.inr (.accept raw))) →
    RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw) = some packet →
    (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet)).map
      (fun keys => keys.2.prekey) = some (setup.dh.publicKey scalar) →
    RegistrationNativeRelatedFamily.Protected (setup.joint.staticDh created.seed (setup.dh.publicKey scalar))
      (PqxdhRefinement.absBytes root.request.input)

def Invariant (trace : Trace) : Prop := ∀ root ∈ trace.roots, Guard (setup := setup) created root

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Actual low Slice admission and raw Init decoding compile to the literal complete typed Accept, including default replies on failure. -/
theorem accept_program (raw : Slice U8) (packet : registration.InitPacket)
    (parsed : RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw) = some packet) :
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.free
      (n := n) (source := source) (E := E) (KemSK := KemSK) setup checks (.inl (.inr (.accept raw))) =
      RegistrationNativeRawAdapter.resultOption <$>
        RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual low callback preserves every root's own raw-Accept protection law. The same source root record and exact packet parse supply the selected coordinate when it is needed later. -/
theorem low_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : RootState × Trace)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (RootState × Trace))
    (prior : Invariant (setup := setup) created before.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low
      setup checks rootImplementation query).run before)) :
    Invariant (setup := setup) created result.2.2 := by
  have scope := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program rootImplementation
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)
    (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query before.1 before.2) result supported
  intro root member
  by_cases old : root ∈ before.2.roots
  · exact prior root old
  · rcases scope.roots root member with earlier | marked
    · exact (old earlier).elim
    · intro raw packet scalar callback parsed selected
      have sameQuery : query = .inl (.inr (.accept raw)) := Option.some.inj (marked.2.1.symm.trans callback)
      subst query
      have actual := supported
      change result ∈ support ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks (.inl (.inr (.accept raw))))).run
          (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter
            (.inl (.inr (.accept raw))) before.1 before.2)) at actual
      rw [accept_program (n := n) (source := source) (E := E) (KemSK := KemSK) (setup := setup) (checks := checks) raw packet parsed] at actual
      simp only [simulateQ_map, StateT.run_map, support_map] at actual
      obtain ⟨reached, called, same⟩ := actual
      have sameState : reached.2 = result.2 := congrArg Prod.snd same
      have related := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.typed_accept
        configuration created credential packet scalar selected
        (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter
          (.inl (.inr (.accept raw))) before.1 before.2) reached called
      rw [sameState] at related
      rcases related root member with earlier | guarded
      · exact (old earlier).elim
      · exact guarded

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The private callback-note compiler preserves that same actual root invariant, without a source projection or root/input equality premise. -/
theorem compiled_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : RootState × Trace)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (RootState × Trace))
    (prior : Invariant (setup := setup) created before.2)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile
        (n := n) (source := source) (E := E) setup checks query)).run before)) :
    Invariant (setup := setup) created result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] at supported
  exact low_query configuration created credential query before result prior supported

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- A retained actual root record uses its original raw authentication occurrence and public prekey coordinate, even when the live source token has already been consumed. -/
theorem lookup (trace : Trace) (prior : Invariant (setup := setup) created trace)
    (root : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root RootState) (member : root ∈ trace.roots)
    (raw : Slice U8) (packet : registration.InitPacket) (scalar : PqxdhJointGapDh.ScalarBytes)
    (callback : root.callback = some (.inl (.inr (.accept raw))))
    (parsed : RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw) = some packet)
    (selected : (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet)).map
      (fun keys => keys.2.prekey) = some (setup.dh.publicKey scalar)) :
    RegistrationNativeRelatedFamily.Protected (setup.joint.staticDh created.seed (setup.dh.publicKey scalar))
      (PqxdhRefinement.absBytes root.request.input) := prior root member raw packet scalar callback parsed selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.accept_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.accept_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.low_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.low_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.compiled_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.compiled_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.lookup
