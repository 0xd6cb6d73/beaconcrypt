-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsTypedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRaw
/-! The fixed original raw Accept parser and indexed compiler retain every observed typed effect, byte cache and full Word state on both parse branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Each original indexed low compiler is exactly the same actual pinned Word source at its fixed pre-call exposure mode. -/
theorem byte_expand_low_run (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateB n source P KemSK) :
    (byteExpand cfg index pinned (.inl (.inl (parsed, query)))).run before =
      (simulateQ (sourceWord cfg index pinned
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks (.inl (.inl (parsed, query))))).run before := by
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService]
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks (.inl (.inl (parsed, query))))
    before.1 before.2
  have regrouped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) packed
  simpa only [sourceWord, Functor.map_map, Prod.mk.eta, id_map'] using regrouped


/-- The actual original indexed byte Accept uses the fixed parser and maps only the reply around its complete observed typed execution. -/
theorem byte_accept_run (parsed : Nat) (raw : Slice U8) (before : StateB n source P KemSK) :
    (byteExpand cfg index pinned (.inl (.inl (parsed, .inl (.inr (.accept raw)))))).run before =
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => pure ((none, []), before)
      | some packet => (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
          (simulateQ (sourceWord cfg index pinned
            (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK)
              cfg.selectedAccept (.inl (.inl (parsed, .inl (.inr (.accept raw)))))))
            ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
              (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept cfg.checks packet)).run [])).run before := by
  rw [byte_expand_low_run]
  cases decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
        RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decoded,
        simulateQ_pure, StateT.run_pure]
  | some packet =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
        RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decoded,
        simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler,
        StateT.run_map]


/-- Actual raw Accept and the original pinned byte compiler agree on replies, observations and every reached private state field. -/
theorem low_accept_source (parsed : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (fun reply => (reply.1,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs (interp cfg pinned) reply.2))
      (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
        ((lowH cfg index parsed (.inl (.inr (.accept raw)))).run before) =
      (byteExpand cfg index pinned (.inl (.inl (parsed, .inl (.inr (.accept raw)))))).run
        (projW cfg.setup.source pinned before) := by
  rw [low_accept_run, byte_accept_run]
  cases decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
      simp only [simulateQ_pure, map_pure,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs]
      rfl
  | some packet =>
      have compared := congrArg (fun work => (fun result =>
        ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$> work)
        (accept_source cfg index pinned
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK)
            cfg.selectedAccept (.inl (.inl (parsed, .inl (.inr (.accept raw)))))) packet before prior)
      simpa only [decoded, simulateQ_map, Functor.map_map, Prod.map_def, id_eq, interp] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_expand_low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_expand_low_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_accept_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_accept_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_source
