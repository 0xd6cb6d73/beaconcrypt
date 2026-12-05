-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRuntime
/-! The original typed commands and raw decoder run on the concrete live opaque controllers. Public parsing and conversion failures retain the original source branches, and only the complete low call resets its root observations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section Typed
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

private def bundleReplyH (result : RustM (Option (alloc.vec.Vec U8))) : RustM (Option Pqxdh.Bytes) := do
  let optional ← result
  .ok (optional.map TranscriptAuthParts.absSlice)

private def buildReplyH (result : RustM (Option (U64 × alloc.vec.Vec U8))) : RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result
  .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

/-- Every typed source command uses its actual opaque controller, original codec choice and stateful callbacks. -/
noncomputable def typedH (cfg : Runtime n source P KemSK E base) (rootIndex : Nat) (exposed : Bool) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (OM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl coin => liftObservedH (beaconCoinsH coin)
  | .inr (.create edPin mlPin keyId) => liftObservedH
      (createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId)
  | .inr (.bundle owner) => liftObservedH
      (bundleReplyH <$> bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)
  | .inr (.accept packet) => acceptObservedH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet
  | .inr (.build handle application) => liftObservedH
      (buildReplyH <$> buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer handle application)
  | .inr (.finish owner packet) => finishObservedH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) rootIndex owner packet
  | .inr (.hmac key message) => pure (cfg.setup.hmac.eval key message)
  | .inr (.hash bytes) => liftObservedH (finishNativeH (worldWorkH (effectsH (.inr (.hash bytes)))))
  | .inr (.serverSend key plaintext) => liftObservedH
      (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inl (.inl (plaintext, key))))
  | .inr (.serverRaw raw) => liftObservedH
      (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inl (.inr raw)))
  | .inr (.beaconSend owner plaintext) => liftObservedH
      (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inr (owner, .inl plaintext)))
  | .inr (.beaconRaw owner raw) => liftObservedH
      (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inr (owner, .inr raw)))

/-- The complete low callback keeps the fixed source raw parser, pre-tick exposure ordinal and reply-before-observations convention. -/
noncomputable def lowH (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) :=
  runObservedH (simulateQ
    (typedH cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
      (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)))

end Typed
#guard_full_output_values typedH includes [acceptObservedH, finishObservedH, buildH, recordH]
#guard_full_output_values lowH includes [RegistrationNativeRawAdapter.adapter,
  RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, runObservedH]
#guard_full_output_values typedH excludes [renderNative, renderKernel]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lowH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lowH
