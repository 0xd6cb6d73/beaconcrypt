-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
/-- Read only the handle returned by an actual successful typed Accept. -/
def allocation (query : RegistrationNativeRawAdapter.TypedSpec.Domain) : RegistrationNativeRawAdapter.TypedSpec.Range query → Option Nat :=
  match query with
  | .inr (.accept _) => fun reply => match reply with | .ok handle => handle | _ => none
  | _ => fun _ => none

private theorem allocation_nonroster (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster query) : allocation query reply = none := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> first | rfl | exact False.elim allowed

variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))


local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual Accept allocates only on a successful handle reply and returns the fresh source position. -/
theorem accept_length (packet : registration.InitPacket)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RustM (Option Nat))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.accept packet))).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length + (allocation (.inr (.accept packet)) reply).isSome.toNat ∧
      ∀ handle, allocation (.inr (.accept packet)) reply = some handle → handle = before.1.1.1.1.1.1.server.sessions.length := by
  have native := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource.typed_support
    configuration created credential selected pairs publicKey challenge candidate exposed (.inr (.accept packet)) before after reply called
  by_cases successful : ∃ handle, reply = .ok (some handle)
  · obtain ⟨handle, rfl⟩ := successful
    obtain ⟨binding, appended, sameHandle, samePacket, stamped, fresh, length⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh
        configuration created credential selected pairs publicKey challenge candidate exposed packet handle
        before.1.1 after.1.1 before.2 after.2 before.1.2 after.1.2 prior called
    simpa [allocation] using And.intro length fresh
  · have noHandle : ∀ handle, reply ≠ .ok (some handle) := fun handle same => successful ⟨handle, same⟩
    unfold RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther at native
    have sessions := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.typedAccept_nohandle setup checks
      RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      packet before.1.1.1 after.1.1.1 reply noHandle native
    have empty : allocation (.inr (.accept packet)) reply = none := by
      cases reply with
      | ok optional => cases optional with
        | none => rfl
        | some handle => exact False.elim (noHandle handle rfl)
      | fail error => rfl
      | div => rfl
    simpa [empty] using congrArg List.length sessions

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Projection of an actual Build reply preserves the same native allocation length on every branch. -/
theorem build_length (handle : Nat) (application : Option (Slice U8))
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RustM (Option (U64 × Pqxdh.Bytes)))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.build handle application))).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length := by
  have native := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource.typed_support
    configuration created credential selected pairs publicKey challenge candidate exposed (.inr (.build handle application)) before after reply called
  let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
    let optional ← value
    .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
  change (reply, after.1.1.1) ∈ support ((simulateQ modelService
    (observe <$> (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
      (.inl (.inr (.build handle application))))))).run before.1.1.1) at native
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map, Set.mem_image] at native
  obtain ⟨⟨nativeReply, middle⟩, actual, same⟩ := native
  have source := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.build_length
    configuration created credential selected pairs publicKey challenge candidate exposed handle application
    before.1.1.1 middle before.1.1.2 nativeReply prior actual
  have sameState : middle = after.1.1.1 := congrArg Prod.snd same
  simpa only [sameState] using source

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual callback outside Accept and Build preserves the entire source session roster. -/
theorem nonroster_length (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster query)
    (called : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length := by
  have native := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource.typed_support
    configuration created credential selected pairs publicKey challenge candidate exposed query before after reply called
  unfold RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther at native
  exact congrArg List.length (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
    RegistrationNativeConcreteCodec.wire query before.1.1.1 (reply, after.1.1.1) allowed native)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual typed call preserves allocation chronology, including failures and consumed slots. -/
theorem typed_length (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length + (allocation query reply).isSome.toNat ∧
      ∀ handle, allocation query reply = some handle → handle = before.1.1.1.1.1.1.server.sessions.length := by
  by_cases allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster query
  · simpa [allocation_nonroster query reply allowed] using
      nonroster_length configuration created credential selected pairs publicKey challenge candidate exposed query before after reply allowed called
  · cases query with
    | inl coin => exact False.elim (allowed trivial)
    | inr command =>
      cases command with
      | accept packet =>
        exact accept_length configuration created credential selected pairs publicKey challenge candidate exposed packet before after reply prior called
      | build handle application =>
        simpa [allocation] using build_length configuration created credential selected pairs publicKey challenge candidate exposed
          handle application before after reply prior called
      | _ => exact False.elim (allowed trivial)

#guard_full_output_values accept_length includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.typedAccept_nohandle]
#guard_full_output_values build_length includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource.typed_support, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.build_length]
#guard_full_output_values nonroster_length includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedSource.typed_support, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions]
#guard_full_output_values typed_length includes [accept_length, build_length, nonroster_length]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.allocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.allocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.accept_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.accept_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.build_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.build_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.nonroster_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.nonroster_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.typed_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.typed_length
