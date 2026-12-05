-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource
/-! Literal native publication/installation effects never issue selected seals. Their exact trees and all native receipt/platform effects are unchanged by unfiltering nonce admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation nonseal_ctx)
variable {n : Nat} {P A : Type}

/-- Every original native effect keeps its exact charged source execution under the unfiltered component. -/
theorem query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    simulateQ (implementation decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query) := by
  rcases query with (native | capability) | coin
  · rfl
  · cases capability with
    | hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, PqxdhServerAuthCtxAmbient.hash,
        simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation]
      exact nonseal_ctx decode crypto key _ (by intro impossible; exact impossible)
    | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | advanceOwner _ _ | installServer _ _ _ | installBeacon _ _ _ => rfl
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, PqxdhServerAuthCtxAmbient.coin,
      simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation]
    exact nonseal_ctx decode crypto key _ (by intro impossible; exact impossible)

/-- Complete adaptive native signing/encoding/install effect programs keep the same literal source execution and probability tree. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A) :
    simulateQ (implementation decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  exact query_source decode crypto key query

/-- Original native stateful continuations preserve every platform and signing receipt coordinate when selected nonce admission is unfiltered. -/
theorem lower_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate (implementation decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work) =
    RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work) := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run, program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source
