-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads
/-! Live record reads use the same unavailable-chain marker as the dynamic source record controller. Missing fields and full skipped material retain their literal optional replies; reading a hidden current chain stops before emission. Neither the emitter nor its symbolic history receives the chain's native bytes. Other source read classes and ancestor knowledge remain separate source obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind request)
open RawCtxSelectedChain (Slot Kernel nativeKernel)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

inductive Value where
  | chain (slot : Slot)
  | material (value : RatchetMaterial)

noncomputable def skipped (current : Kernel) (sequence : U64) : core.option.Option RatchetMaterial :=
  (refined_receive_key_total current sequence).choose

/-- The symbolic-chain kernel executes the literal total guarded source skipped-key lookup; no cache-consistency or successful-lookup premise is required. -/
theorem skipped_exact (current : Kernel) (sequence : U64) :
    refined_receive_key current sequence = ok (skipped current sequence) :=
  (refined_receive_key_total current sequence).choose_spec

/-- The exact optional complete skipped material does not read either unavailable chain coordinate. -/
theorem skipped_source (target : RatchetChain) (current : Kernel) (sequence : U64) :
    RawCtxProtocolReveals.skippedKey (nativeKernel target current) sequence = skipped current sequence := by
  have native := RawCtxProtocolReveals.skipped_exact (nativeKernel target current) sequence
  change refined_receive_key (RawCtxChainInterpretation.mapChains (RawCtxSelectedChain.interpret target)
    (RawCtxSelectedChain.interpret target) current) sequence = _ at native
  rw [RawCtxChainInterpretation.receive_key_chains, skipped_exact] at native
  exact (RustM.ok.inj native).symm

noncomputable def reply : Kind → Option Kernel → Option Value
  | _, none => none
  | .sendChain, some current => some (.chain current.send_chain)
  | .receiveChain, some current => some (.chain current.receive_chain)
  | .skipped sequence, some current => match skipped current sequence with
      | .None => none
      | .Some material => some (.material material)

def interpret (target : RatchetChain) : Option Value → Option (Secret source KemSK)
  | none => none
  | some (.chain slot) => some (.chain (RawCtxSelectedChain.interpret target slot))
  | some (.material material) => some (.material material)

def emit : Option Value → Option (Option (Secret source KemSK))
  | none => some none
  | some (.chain .hidden) => none
  | some (.chain (.known chain)) => some (some (.chain chain))
  | some (.material material) => some (some (.material material))

/-- Emitting a literal optional source value requires no selected input; a hidden current chain cannot be returned to the continuation. -/
theorem emit_exact (target : RatchetChain) (value : Option Value) (actual : Option (Secret source KemSK))
    (emitted : emit value = some actual) : interpret target value = actual := by
  cases value with
  | none => exact Option.some.inj emitted
  | some value => cases value with
    | chain slot => cases slot with
      | hidden => cases emitted
      | known chain => exact Option.some.inj emitted
    | material material => exact Option.some.inj emitted

/-- Only a successful unavailable current-chain read stops; absent owners, inactive phases and malformed/missing skipped entries remain actual failed reads. -/
theorem stopped_iff (value : Option Value) :
    emit (source := source) (KemSK := KemSK) value = none ↔ value = some (.chain .hidden) := by
  cases value with
  | none => simp only [emit, reduceCtorEq]
  | some value => cases value with
    | chain slot => cases slot <;> simp only [emit, reduceCtorEq, Option.some.injEq, Value.chain.injEq]
    | material material => simp only [emit, reduceCtorEq, Option.some.injEq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.stopped_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.stopped_iff
