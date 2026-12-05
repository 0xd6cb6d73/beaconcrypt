-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
/-! The actual original ledger's secrecy controller lowers only its real coins and sends, and cannot enter public Accept. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
open BeaconcryptCore.Refinement
variable {Reader Response : Type}
private theorem transfer {I J A : Type} {spec : OracleSpec I} {target : OracleSpec J}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec A)
    {P : I → Prop} {Q : J → Prop} (safe : work.AllQueriesSatisfy P)
    (leaves : ∀ query, P query → (implementation query).AllQueriesSatisfy Q) :
    (simulateQ implementation work).AllQueriesSatisfy Q := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (leaves query safe.1) (fun reply => ih reply (safe.2 reply))

/-- The literal complete hidden-bit/fresh-message ledger callback retains its original draws and sends and contains no Low Accept. -/
theorem secrecy_noaccept (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (secrecy : PqxdhDeploymentInterface.Secrecy)
    (before : RegistrationNativeLedger.State) :
    (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr secrecy)).run before)).AllQueriesSatisfy
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow := by
  have safe : ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr secrecy)).run before).AllQueriesSatisfy
      (fun query => PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true) := by
    apply (isQueryBoundP_zero_iff _ _).mp
    simpa only [Bool.not_eq_true] using RegistrationNativeLedger.secrecy_frame crypto codec serverKid bounds secrecy before
  apply transfer _ _ safe
  intro query allowed
  rcases query with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      allQueriesSatisfy_query_iff, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow]
  · cases command with
    | serverSend key bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
      by_cases fits : bytes.length ≤ Usize.max
      · simp only [dite_eq_left fits, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        rw [allQueriesSatisfy_query_iff]
        trivial
      · simp only [dite_eq_right fits]
        rw [allQueriesSatisfy_query_iff]
        trivial
    | beaconSend owner bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
      by_cases fits : bytes.length ≤ Usize.max
      · simp only [dite_eq_left fits, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
        rw [allQueriesSatisfy_query_iff]
        trivial
      · simp only [dite_eq_right fits]
        rw [allQueriesSatisfy_query_iff]
        trivial
    | _ => simp [PqxdhDeploymentSecrecy.coinOrSend, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand] at allowed

private theorem upper_public (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P query = (do
      let reply ← (RegistrationNativeInterface.FullSpec.query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) : OracleComp RegistrationNativeInterface.FullSpec _)
      pure (RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) reply)) := by
  rcases query with (coin | command) | secrecy
  · rfl
  · cases command <;> rfl
  · rfl

/-- The literal Mode-P source handler retains its original full native ledger result while applying exactly its public reply projection. -/
theorem original_source (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before =
      (fun result => (RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) result.1, result.2)) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
          ((RegistrationNativeLedger.handler crypto codec serverKid bounds (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose, upper_public,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  simp only [QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp]

/-- The original public interface's syntactic non-Accept cases, including its secrecy controllers. -/
def NonAccept : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain → Prop
  | .inl (.inr (.accept _)) => False
  | _ => True

private theorem map_scope {I A B : Type} {spec : OracleSpec I} {P : I → Prop}
    (work : OracleComp spec A) (observe : A → B) (safe : work.AllQueriesSatisfy P) :
    (observe <$> work).AllQueriesSatisfy P := by
  simpa only [allQueriesSatisfy_def, isQueryBound_map_iff] using safe

/-- Every actual original Mode-P ledger callback outside Accept lowers to a concrete non-Accept Low program. -/
theorem original_noaccept (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : RegistrationNativeLedger.State)
    (allowed : NonAccept query) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before).AllQueriesSatisfy
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow := by
  rw [original_source]
  apply map_scope
  cases query with
  | inr secrecy => exact secrecy_noaccept crypto codec serverKid bounds (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy) before
  | inl core =>
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativeLedger.query_forward, simulateQ_map, simulateQ_spec_query]
    apply map_scope
    cases core with
    | inl coin => simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, allQueriesSatisfy_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow]
    | inr command =>
      have literal : RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) =
          RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr command) := by
        simpa only [RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] using
          RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr command)
      rw [RegistrationNativePlatformPublicAdapterInterface.nativeCore, literal,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, allQueriesSatisfy_query_iff]
      cases command <;> exact allowed

/-- The actual original public Accept is exactly one Low Accept and its literal successful-or-refused query/reply ledger append. -/
theorem accept_source (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (raw : Slice U8) (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      (.inl (.inr (.accept raw)))).run before =
      (fun reply => (reply, RegistrationNativeLedger.record before ⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), reply⟩)) <$>
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.accept raw)) := by
  rw [original_source]
  simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedger.query_forward,
    simulateQ_map, simulateQ_spec_query, RegistrationNativeInterface.project]
  have literal : RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.accept (TranscriptAuthParts.absSlice raw))) =
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.accept raw)) := by
    simpa only [RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr (.accept raw))
  simp only [literal, Functor.map_map, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project]

#guard_full_output_values secrecy_noaccept includes [RegistrationNativeLedger.secrecy_frame]
#guard_full_output_values original_noaccept includes [original_source, secrecy_noaccept, RegistrationNativePlatformPublicAdapterLedgerCompile.original]
#guard_full_output_values accept_source includes [original_source, RegistrationNativePlatformPublicAdapterLedgerCompile.original]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler includes [RegistrationNativeLedger.handler, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.secrecy_noaccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.secrecy_noaccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_noaccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_noaccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.accept_source
