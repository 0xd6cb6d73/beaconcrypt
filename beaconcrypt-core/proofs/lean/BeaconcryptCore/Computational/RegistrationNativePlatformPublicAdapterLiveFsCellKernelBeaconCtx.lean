-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpeningBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
/-! A Beacon first opening supplies the selected CTX key only through the private payload oracle. The public completion retains a slot-parametric kernel; no source root, protected chain or selected message key is passed to this client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed)
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening (call)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (decoder)

private def rustOption : Option Pqxdh.Bytes → core.option.Option Pqxdh.Bytes
  | none => .None
  | some value => .Some value

/-- Only the successful result's kernel payload is replaced; every source error and rejection is preserved. -/
def conceal (kernel : Kernel) (result : RustM RegistrationBeaconRecordExecutor.Result) :
    RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) :=
  match result with
  | .ok (.Ok completed) => .ok (.Ok ⟨completed.control, completed.binding, kernel, completed.application⟩)
  | .ok (.Err aborted) => .ok (.Err aborted)
  | .fail error => .fail error
  | .div => .div

/-- Source validation and returned plaintext decide the same public completion; the template kernel is never returned. -/
noncomputable def render (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel)
    (reply : Option Pqxdh.Bytes) : RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) :=
  conceal kernel (RegistrationBeaconBoundSource.observe descriptor
    (PqxdhRecordLiftWorld.kernel .beacon (RegistrationBoundKeySchedule.zero, RegistrationBoundKeySchedule.zero))
    (RawCtxOwnerResult.mapReply (fun value => ⟨value, (RegistrationBeaconBoundSource.frame descriptor).sender, 1#u64⟩) (rustOption reply)))

/-- Private interpretation restores exactly the native source completion for every optional opening reply. -/
theorem render_source (interpret : Kernel → ratchet.concrete.ConcreteRatchetKernel)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (reply : Option Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted interpret)
      (render descriptor kernel reply) =
    RegistrationBeaconBoundSource.observe descriptor (interpret kernel)
      (RawCtxOwnerResult.mapReply (fun value => ⟨value, (RegistrationBeaconBoundSource.frame descriptor).sender, 1#u64⟩) (rustOption reply)) := by
  cases reply with
  | none => rfl
  | some plaintext =>
    simp only [render, rustOption, RawCtxOwnerResult.mapReply, RegistrationBeaconBoundSource.observe,
      RegistrationRawReceiveBridge.finishAdmission]
    cases represented : RegistrationAuthenticationShared.openedBytes (some plaintext) with
    | none => rfl
    | some value => simp only; split_ifs <;> rfl

/-- The source's real frame check precedes the one key-free payload call. -/
noncomputable def client (slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (nonce : NonceOutput) (kernel : Kernel) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted)) :=
  if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    render descriptor kernel <$> call slot ⟨.hidden nonce, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- In the parsed source branch the selected payload service gives the exact source opening and complete shared hash state. -/
theorem selected_source (slot : Nat) (key : RootOutput) (nonce : NonceOutput)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState)
    (valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor))
    (width : (absBytes descriptor.binding.associated_data).length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload = some slices) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (client slot descriptor nonce kernel)).run state =
      (fun result => (render descriptor kernel result.1,
        RawCtxSelectedMessageOpening.retain slot (.hidden nonce) state result.2)) <$>
        RawCtxCanonicalOpening.sourceOpening crypto
          (RawCtxSelectedMessageOpening.nativeInput key nonce 1#u64 (RegistrationBeaconBoundSource.context descriptor))
          (RawCtxCanonicalOpening.selectedTarget
            (RawCtxSelectedMessageOpening.nativeInput key nonce 1#u64 (RegistrationBeaconBoundSource.context descriptor)) slices parsed width)
          (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry slot (.hidden nonce) state)) := by
  simp only [client, valid, ite_true, simulateQ_map, StateT.run_map]
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.selected_call slot key nonce 1#u64
    (RegistrationBeaconBoundSource.context descriptor) crypto state width slices parsed]
  simp only [Functor.map_map]

/-- Either selected or known material follows the actual first-frame admission; selected material carries only a nonce. -/
noncomputable def genericClient (slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (material : Slot) (kernel : Kernel) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted)) :=
  if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    render descriptor kernel <$> call slot ⟨material, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- The actual context and frame produce the same native source opening for either material branch, including byte aliases. -/
noncomputable def genericSource (slot : Nat) (key : RootOutput) (material : Slot)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) × AdaptiveCtxDynamicKnownKeys.SourceState) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    let parsed := (RawCtxFrameDecoding.fromPayload_some_iff (RegistrationBeaconBoundSource.frame descriptor).payload).mpr valid.2.1
    let input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext :=
      ⟨material, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩
    let native := RawCtxInterpretedArguments.toOpenInput (RawCtxInterpretedArguments.mapInput (interpret key) input)
    (fun result => (render descriptor kernel result.1,
      RawCtxSelectedMessageOpening.retain slot material state result.2)) <$>
      RawCtxCanonicalOpening.sourceOpening crypto native
        (RawCtxCanonicalOpening.selectedTarget native parsed.choose parsed.choose_spec valid.2.2)
        (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry slot material state))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), state)

/-- Both source material branches and every source frame rejection are derived without an external parse or success premise. -/
theorem generic_source (slot : Nat) (key : RootOutput) (material : Slot)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (genericClient slot descriptor material kernel)).run state =
      genericSource slot key material descriptor kernel crypto state := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [genericClient, valid, ite_true, simulateQ_map, StateT.run_map, genericSource, Aeneas.dite_true]
    let parsed := (RawCtxFrameDecoding.fromPayload_some_iff (RegistrationBeaconBoundSource.frame descriptor).payload).mpr valid.2.1
    rw [RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source slot key
      ⟨material, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩ crypto state valid.2.2 parsed.choose parsed.choose_spec]
    simp only [Functor.map_map]
  · simp [genericSource, genericClient, valid, StateT.run_pure]

/-- Private reconstruction for the real optional plaintext and either selected or known material. -/
noncomputable def genericRestored (slot : Nat) (key : RootOutput) (material : Slot)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel)
    (interpretKernel : Kernel → ratchet.concrete.ConcreteRatchetKernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp (RustM RegistrationBeaconRecordExecutor.Result × AdaptiveCtxDynamicKnownKeys.SourceState) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    let parsed := (RawCtxFrameDecoding.fromPayload_some_iff (RegistrationBeaconBoundSource.frame descriptor).payload).mpr valid.2.1
    let input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext :=
      ⟨material, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩
    let native := RawCtxInterpretedArguments.toOpenInput (RawCtxInterpretedArguments.mapInput (interpret key) input)
    (fun result => (RegistrationBeaconBoundSource.observe descriptor (interpretKernel kernel)
        (RawCtxOwnerResult.mapReply (fun value => ⟨value, (RegistrationBeaconBoundSource.frame descriptor).sender, 1#u64⟩) (rustOption result.1)),
      RawCtxSelectedMessageOpening.retain slot material state result.2)) <$>
      RawCtxCanonicalOpening.sourceOpening crypto native
        (RawCtxCanonicalOpening.selectedTarget native parsed.choose parsed.choose_spec valid.2.2)
        (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry slot material state))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), state)

/-- Exact native reconstruction handles both material branches, including equal-byte known/selected aliases, and all failure states. -/
theorem generic_restore (slot : Nat) (key : RootOutput) (material : Slot)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel)
    (interpretKernel : Kernel → ratchet.concrete.ConcreteRatchetKernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted interpretKernel) result.1, result.2)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (genericClient slot descriptor material kernel)).run state =
    genericRestored slot key material descriptor kernel interpretKernel crypto state := by
  rw [generic_source]
  unfold genericSource genericRestored
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [valid, Aeneas.dite_true, Functor.map_map]
    apply map_congr
    intro result
    simp only [render_source]
  · simp [valid, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.successful]

#guard_full_output_values generic_restore includes [generic_source, render_source]
#guard_full_output_values generic_source includes [RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source, RawCtxFrameDecoding.fromPayload_some_iff]
#guard_full_output_values genericClient excludes [RawCtxSelectedMessageKey.interpret]
/-- Selected first openings spend at most one raw CTX call; known first material spends none. -/
theorem generic_raw_bound (slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (material : Slot) (kernel : Kernel) :
    (genericClient slot descriptor material kernel).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery)
      (match material with | .hidden _ => 1 | .known _ => 0) := by
  unfold genericClient
  split
  · rw [isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_raw_bound slot
        ⟨material, 1#u64, RegistrationBeaconBoundSource.context descriptor⟩
  · simp

#guard_full_output_values generic_raw_bound includes [RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_raw_bound]
/-- The private source interpretation branches on the actual source frame, deriving payload parsing and AD width inside the admitted branch. -/
noncomputable def nativeSource (slot : Nat) (key : RootOutput) (nonce : NonceOutput)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) × AdaptiveCtxDynamicKnownKeys.SourceState) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    let parsed := (RawCtxFrameDecoding.fromPayload_some_iff (RegistrationBeaconBoundSource.frame descriptor).payload).mpr valid.2.1
    let input := RawCtxSelectedMessageOpening.nativeInput key nonce 1#u64 (RegistrationBeaconBoundSource.context descriptor)
    (fun result => (render descriptor kernel result.1,
      RawCtxSelectedMessageOpening.retain slot (.hidden nonce) state result.2)) <$>
      RawCtxCanonicalOpening.sourceOpening crypto input
        (RawCtxCanonicalOpening.selectedTarget input parsed.choose parsed.choose_spec valid.2.2)
        (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry slot (.hidden nonce) state))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), state)

/-- All source frame outcomes agree without a caller-supplied parsing, validity or opening-success premise. -/
theorem source (slot : Nat) (key : RootOutput) (nonce : NonceOutput)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (client slot descriptor nonce kernel)).run state =
      nativeSource slot key nonce descriptor kernel crypto state := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [nativeSource, valid, Aeneas.dite_true]
    exact selected_source slot key nonce descriptor kernel crypto state valid valid.2.2 _ _
  · simp [nativeSource, client, valid, StateT.run_pure]

/-- Private reconstruction of every optional payload reply uses the native kernel only at the source boundary. -/
noncomputable def restoredSource (slot : Nat) (key : RootOutput) (nonce : NonceOutput)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel)
    (interpret : Kernel → ratchet.concrete.ConcreteRatchetKernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp (RustM RegistrationBeaconRecordExecutor.Result × AdaptiveCtxDynamicKnownKeys.SourceState) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
    let parsed := (RawCtxFrameDecoding.fromPayload_some_iff (RegistrationBeaconBoundSource.frame descriptor).payload).mpr valid.2.1
    let input := RawCtxSelectedMessageOpening.nativeInput key nonce 1#u64 (RegistrationBeaconBoundSource.context descriptor)
    (fun result => (RegistrationBeaconBoundSource.observe descriptor (interpret kernel)
        (RawCtxOwnerResult.mapReply (fun value => ⟨value, (RegistrationBeaconBoundSource.frame descriptor).sender, 1#u64⟩) (rustOption result.1)),
      RawCtxSelectedMessageOpening.retain slot (.hidden nonce) state result.2)) <$>
      RawCtxCanonicalOpening.sourceOpening crypto input
        (RawCtxCanonicalOpening.selectedTarget input parsed.choose parsed.choose_spec valid.2.2)
        (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry slot (.hidden nonce) state))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), state)

/-- Exact private restoration preserves source admission, plaintext, native kernel and the entire shared cryptographic state. -/
theorem restore_source (slot : Nat) (key : RootOutput) (nonce : NonceOutput)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : Kernel)
    (interpret : Kernel → ratchet.concrete.ConcreteRatchetKernel) (crypto : Pqxdh.Crypto)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted interpret) result.1, result.2)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (client slot descriptor nonce kernel)).run state =
    restoredSource slot key nonce descriptor kernel interpret crypto state := by
  rw [source]
  unfold nativeSource restoredSource
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [valid, Aeneas.dite_true, Functor.map_map]
    apply map_congr
    intro result
    simp only [render_source]
  · simp [valid, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.successful]

#guard_full_output_values restore_source includes [source, render_source]
#guard_full_output_values source includes [selected_source, RawCtxFrameDecoding.fromPayload_some_iff]
#guard_full_output_values render_source includes [RegistrationRawReceiveBridge.finishAdmission]
#guard_full_output_values selected_source includes [RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.selected_call]
#guard_full_output_values client excludes [RawCtxSelectedMessageKey.interpret]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.conceal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.conceal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.render_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.render_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.nativeSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.nativeSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.restoredSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.restoredSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.restore_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.restore_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericRestored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericRestored
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_raw_bound
