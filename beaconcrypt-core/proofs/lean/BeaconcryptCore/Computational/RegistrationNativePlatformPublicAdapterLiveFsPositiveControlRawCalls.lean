-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFirstPhaseSupport
/-! The unchanged public raw calls keep their pin and packet parsers and return the complete typed callback state. These exact computation laws retain the actual pre-tick exposure ordinal and root observations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

private theorem raw_ml_pin (bytes : Array U8 1952#usize) :
    RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice bytes.to_slice) = some bytes := by
  unfold RegistrationNativeWire.parseMldsaPin
  have width : (TranscriptAuthParts.absSlice bytes.to_slice).length = 1952 := by
    simp only [TranscriptAuthParts.absSlice, List.length_map, Array.to_slice]
    exact bytes.property
  rw [dite_eq_left width]
  congr 1
  apply Subtype.ext
  exact congrArg (fun value : Slice U8 => value.val) (AdapterPublicConcreteCodecs.input_roundtrip bytes.to_slice)

private theorem raw_state_map {State A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT State m A) (before : State) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index parsed : Nat)

set_option backward.isDefEq.respectTransparency false in
/-- Raw Create parses the original published pin arrays and maps only the reply of the actual complete Create callback. -/
theorem raw_create_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1, []), result.2)) <$>
        (createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge edPin mlPin keyId).run before := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterPinArrays.pin, raw_ml_pin,
    simulateQ_map, typedH]
  simp only [runObservedH, StateT.run, raw_state_map, liftObservedH, Functor.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Raw Bundle preserves the original byte conversion, empty local root report and entire actual reached state. -/
theorem raw_bundle_run (owner : Nat) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before =
      (fun result => ((RegistrationNativeRawAdapter.resultOption
        (RegistrationNativePlatformBundleEncodingMap.optional TranscriptAuthParts.absSlice result.1), []), result.2)) <$>
        (bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge cfg.writer owner).run before := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter, simulateQ_map, typedH]
  simp only [runObservedH, StateT.run, raw_state_map, liftObservedH, Functor.map_map]
  congr 1
  funext ⟨reply, after⟩
  cases reply <;> rfl

/-- Successfully parsed raw Accept uses the same packet, original pre-tick exposure and complete typed observation result. -/
theorem raw_accept_run (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.accept raw)))).run before =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        (acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, .inl (.inr (.accept raw))))))
          cfg.reserveRegistration index packet).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_run, decoded]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A supported actual Create result becomes the same raw owner reply and reached state under any fixed cell interpreter. -/
theorem raw_create_supported (impl : QueryImpl CellSpec ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owner : Nat) (before after : StateH n source P KemSK)
    (supported : (.ok (some owner), after) ∈ support (simulateQ impl
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before))) :
    ((some owner, []), after) ∈ support (simulateQ impl
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) := by
  rw [raw_create_run, simulateQ_map, support_map]
  exact ⟨(.ok (some owner), after), supported, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A supported actual Bundle result returns those same bytes and the same complete state through the raw callback. -/
theorem raw_bundle_supported (impl : QueryImpl CellSpec ProbComp)
    (owner : Nat) (raw : alloc.vec.Vec U8) (before after : StateH n source P KemSK)
    (supported : (.ok (some raw), after) ∈ support (simulateQ impl
      ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge cfg.writer owner).run before))) :
    ((some (TranscriptAuthParts.absSlice raw), []), after) ∈ support (simulateQ impl
      ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before)) := by
  rw [raw_bundle_run, simulateQ_map, support_map]
  exact ⟨(.ok (some raw), after), supported, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The same actual token, root observations and full poststate pass through raw Accept with its original parsed-attempt exposure. -/
theorem raw_accept_supported (impl : QueryImpl CellSpec ProbComp)
    (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (token : Nat) (observed : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (before after : StateH n source P KemSK)
    (supported : ((.ok (some token), observed), after) ∈ support (simulateQ impl
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge
        (decide (parsed = cfg.selectedAccept)) cfg.reserveRegistration index packet).run before))) :
    ((some token, observed), after) ∈ support (simulateQ impl
      ((lowH cfg index parsed (.inl (.inr (.accept raw)))).run before)) := by
  rw [raw_accept_run cfg index parsed raw packet decoded, simulateQ_map, support_map]
  exact ⟨((.ok (some token), observed), after), supported, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_supported
