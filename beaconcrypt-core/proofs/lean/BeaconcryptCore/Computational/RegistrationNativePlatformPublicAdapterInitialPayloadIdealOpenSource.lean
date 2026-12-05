-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource
/-! The literal corrected selected Finish client, including every malformed/replayed branch, retains its entire known reduction store in the genuine ordinary random experiment. Only its legitimate application result and selected replay bytes are projected. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource
open CtxRomAuth AdaptiveCtxReceive
open RegistrationBeaconBoundSource (PublicAgreement)
open RegistrationNativePlatformPublicAdapterInitialPayloadReceiver (publicFinish)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (project)
variable {A : Type}

def RawOnly (query : ReceiveSpec.Domain) : Prop := ∃ bytes, query = .inr bytes

private theorem raw_reduction (crypto : Pqxdh.Crypto) (work : OracleComp ReceiveSpec A)
    (rawOnly : AllQueriesSatisfy work RawOnly) (before : AdaptiveCtxDynamicKnownKeys.ReductionState) :
    AdaptiveCtxDynamicKnownKeys.wrapped crypto (simulateQ RawCtxSelectedSealConsumer.liftSelected work) before =
      (fun value => (value,before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    obtain ⟨bytes,rfl⟩ := ((allQueriesSatisfy_query_bind_iff _ _ _).mp rawOnly).1
    change (do
      let answer ← ReceiveSpec.query (.inr bytes)
      AdaptiveCtxDynamicKnownKeys.wrapped crypto
        (simulateQ RawCtxSelectedSealConsumer.liftSelected (next answer)) before :
        OracleComp ReceiveSpec (A × AdaptiveCtxDynamicKnownKeys.ReductionState)) = _
    rw [map_bind]
    exact bind_congr fun answer => ih answer (((allQueriesSatisfy_query_bind_iff _ _ _).mp rawOnly).2 answer) before

/-- The actual source sequence-one opening client asks only its original raw request, with no public hash, seal, known-key service or added coin. -/
theorem ordinary_raw (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.ordinary descriptor nonce seed) RawOnly := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.ordinary
  split
  · split
    · trivial
    · apply (isQueryBound_map_iff _ _ () _ _).mpr
      exact (allQueriesSatisfy_query_iff _ _).mpr ⟨_,rfl⟩
  · trivial

/-- The exact actual selected Finish has the same ordinary raw tree and preserves every known history and selected public-request entry. -/
theorem reduction_source (crypto : Pqxdh.Crypto) (descriptor : PublicAgreement) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (before : AdaptiveCtxDynamicKnownKeys.ReductionState) :
    AdaptiveCtxDynamicKnownKeys.wrapped crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed) before =
      (fun value => (value,before)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.ordinary descriptor nonce seed := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.selected]
  exact raw_reduction crypto _ (ordinary_raw descriptor nonce seed) before

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The genuine ordinary one-key random experiment of the actual corrected selected opening has its complete public Finish/cache quotient and unchanged reduction store, including malformed, modified and replayed responses. -/
theorem source_law (decode : RawDecoder) (crypto : Pqxdh.Crypto) (descriptor : PublicAgreement) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (before : ReceiveState) :
    (fun result => ((publicFinish result.1.1,result.1.2),project result.2)) <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
        (AdaptiveCtxDynamicKnownKeys.wrapped crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed) known)).run before =
      (fun result => ((result.1,known),result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode)
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client descriptor nonce seed)).run (project before) := by
  rw [reduction_source]
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client_source decode descriptor nonce seed before
  have mapped := congrArg (Functor.map (fun result => ((result.1,known),result.2))) actual
  simpa only [simulateQ_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.RawOnly' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.RawOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.ordinary_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.ordinary_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.reduction_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.reduction_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.source_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource.source_law
