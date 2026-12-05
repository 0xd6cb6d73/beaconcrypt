-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedDispatch
/-! The concrete erased typed work follows every original command, retaining whole reached state and observations. Literal byte adapters are tied to the actual original bundle/build steps; component restriction and compiler joins are discharged separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- Literal byte adapter of the original typed bundle branch. -/
def typedBundleBytes (result : RustM (Option (alloc.vec.Vec U8))) : RustM (Option Pqxdh.Bytes) := do
  let optional ← result
  .ok (optional.map TranscriptAuthParts.absSlice)

/-- Literal byte adapter of the original typed build branch, including missing-helper refusal. -/
def typedBuildBytes (result : Option (RustM (Option (U64 × alloc.vec.Vec U8)))) :
    RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result.getD (.ok none)
  .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

theorem typed_bundle_step
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (owner : Nat) (before : ObservedSlotState n source P KemSK) :
    (Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before =
      (Commands.liftObserved (typedBundleBytes <$>
        BeaconBundle.bundle cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge cfg.writer owner)).run before := by
  rfl

theorem typed_build_step
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : ObservedSlotState n source P KemSK) :
    (Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before =
      (Commands.liftObserved (typedBuildBytes <$>
        Build.build cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application)).run before := by
  rfl

/-- One complete retained component work item, with the original ordered observation list and SAME returned replay state. The retained-query obligation is proved at actual compiler applications. -/
noncomputable def typedRetainedWork {Kept S A : Type} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat)
    (work : StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec) A)
    (before : ObservedViewType n source P KemSK) (replay : S) :
    ProbComp ((A × ObservedViewType n source P KemSK) × S) :=
  (simulateQ handler (simulateQ (retainedKnownQuery keep)
    (simulateQ (evaluateCells kdf world stop direction position) (work.run before)))).run replay

/-- Actual whole typed erased work. Finish uses its reached-state projection, Records use their computed input arguments, and all other original reply carriers remain intact. -/
noncomputable def erasedTypedWork {Kept S : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (before : ObservedViewType n source P KemSK) (replay : S) :
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) →
      ProbComp ((TypedReplyAt Kept
        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before.2) query ×
        ObservedViewType n source P KemSK) × S)
  | .inl coin => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedLiftObserved (erasedBeaconCoins (source := source) coin)) before replay
  | .inr (.create edPin mlPin keyId) => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedLiftObserved (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge
        edPin mlPin keyId direction position)) before replay
  | .inr (.bundle owner) => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedLiftObserved (typedBundleBytes <$> erasedBundled (source := source) cfg.setup cfg.writer owner)) before replay
  | .inr (.accept packet) => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedObservedAccept (source := source) cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
        cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet) before replay
  | .inr (.build handle application) => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedLiftObserved (typedBuildBytes <$> erasedBuild (source := source) cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
        cfg.reservePeer cfg.helper cfg.writer handle application)) before replay
  | .inr (.finish owner packet) => erasedObservedFinish keep handler cfg.setup cfg.selected cfg.pairs cfg.publicKey
      cfg.challenge exposed world stop direction position rootIndex owner packet before replay
  | .inr (.hmac key message) => pure ((cfg.setup.hmac.eval key message, before), replay)
  | .inr (.hash bytes) => typedRetainedWork keep handler cfg.setup.source world stop direction position
      (erasedLiftObserved (erasedHashWord (source := source) bytes)) before replay
  | .inr (.serverSend key plaintext) =>
      (simulateQ handler (erasedRecordObserved keep cfg.setup.source world stop direction position cfg.reserveFrame
        cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, key))) before)).run replay
  | .inr (.serverRaw raw) =>
      (simulateQ handler (erasedRecordObserved keep cfg.setup.source world stop direction position cfg.reserveFrame
        cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)) before)).run replay
  | .inr (.beaconSend owner plaintext) =>
      (simulateQ handler (erasedRecordObserved keep cfg.setup.source world stop direction position cfg.reserveFrame
        cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)) before)).run replay
  | .inr (.beaconRaw owner raw) =>
      (simulateQ handler (erasedRecordObserved keep cfg.setup.source world stop direction position cfg.reserveFrame
        cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw)) before)).run replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBundleBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBundleBytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBuildBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBuildBytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRetainedWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRetainedWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedWork

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBundleBytes includes [
  TranscriptAuthParts.absSlice]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBuildBytes includes [
  TranscriptAuthParts.absSlice]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRetainedWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retainedKnownQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRetainedWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBundleBytes,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedBuildBytes,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedObservedFinish,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordObserved]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
