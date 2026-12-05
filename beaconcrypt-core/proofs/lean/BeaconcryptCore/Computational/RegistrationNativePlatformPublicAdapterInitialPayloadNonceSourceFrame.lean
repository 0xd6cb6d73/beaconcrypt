-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame
/-! Unfiltering selected nonce admission changes only selected sealing. Original shared effects and the complete current initial opening retain their literal full source execution. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource (component)
variable {A : Type}

def IsSeal : Spec.Domain → Prop
  | .inl (.inl (.inr (.inr _))) => True
  | _ => False

instance : DecidablePred IsSeal := fun query => by
  rcases query with ((coin | (hash | input)) | raw) | known
  all_goals unfold IsSeal; infer_instance

/-- Every request except selected sealing has exactly the original complete source implementation. -/
theorem query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (excluded : ¬ IsSeal query) :
    component decode crypto key query = sourceImpl true decode crypto key query := by
  rcases query with ((coin | (hash | input)) | raw) | known
  · rfl
  · rfl
  · exact (excluded trivial).elim
  · rfl
  · rfl

/-- Every adaptive source program without selected seals has the exact same complete source run, including its private histories and native results. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (bounded : work.IsQueryBoundP IsSeal 0) :
    simulateQ (component decode crypto key) work = simulateQ (sourceImpl true decode crypto key) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have excluded := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, query_source decode crypto key query excluded]
    apply bind_congr
    intro reply
    exact ih reply (by simpa only [ite_eq_right excluded] using bounded.2 reply)

/-- The actual shared-only compiler surface discharges selected-seal exclusion internally from its existing source-tree bill. -/
theorem shared_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate 0) :
    simulateQ (component decode crypto key) work = simulateQ (sourceImpl true decode crypto key) work := by
  apply program_source decode crypto key work
  apply IsQueryBoundP.of_imp _ bounded
  intro query selected
  rcases query with ((coin | (hash | input)) | raw) | known
  · exact False.elim selected
  · exact False.elim selected
  · exact True.intro
  · exact False.elim selected
  · exact False.elim selected

/-- Literal corrected initial Finish is unchanged by unfiltering selected seals, for every malformed, modified, replayed or successful opening. -/
theorem opening_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    simulateQ (component decode crypto key) (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed) =
      simulateQ (sourceImpl true decode crypto key) (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed) := by
  apply program_source
  apply IsQueryBoundP.of_imp _ (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound descriptor nonce seed)
  intro query selected
  rcases query with ((coin | (hash | input)) | raw) | known
  · exact False.elim selected
  · exact False.elim selected
  · exact True.intro
  · exact False.elim selected
  · exact False.elim selected


private theorem after_erase (before : SourceState) (input : CtxSealInput) (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input record cache) =
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after
        (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before) input record cache := rfl

/-- Unfiltered source queries retain the same full operational public-input-only quotient as the original checked component. -/
theorem query_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : SourceState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase <$>
      (component decode crypto key query).run before =
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase <$>
      (component decode crypto key query).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before) := by
  rcases query with ((coin | (hash | input)) | raw) | known
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query true decode crypto key _ before
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query true decode crypto key _ before
  · simp only [component, StateT.run, Functor.map_map, Prod.map, id_eq, after_erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.idempotent,
      (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.retained before).1]
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query true decode crypto key _ before
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query true decode crypto key _ before


noncomputable def quotient (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT SourceState ProbComp) := fun query before =>
  Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase <$>
    (component decode crypto key query).run before

/-- Every adaptive unfiltered source program preserves the full operational history quotient, erasing only selected public-input instrumentation. -/
theorem program_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (before : SourceState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase <$>
      (simulateQ (component decode crypto key) work).run before =
      (simulateQ (quotient decode crypto key) work).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase
    (query_frame decode crypto key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.shared_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.shared_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.program_frame
