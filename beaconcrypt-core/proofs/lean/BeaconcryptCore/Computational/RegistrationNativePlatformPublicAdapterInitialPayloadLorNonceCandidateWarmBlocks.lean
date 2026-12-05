-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! Actual unfiltered frontend callbacks retain their literal typed tags and complete demand/seal sublogs. The logger erases to the same real callback and preserves the original per-callback source facts and eager source embedding internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent isBuild)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "controller" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign
  selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key

noncomputable def masked : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)) ProbComp) := fun query before =>
  (fun result => (result.1.1.1, ((result.1.1.2,result.2),before.2 ++ [(query,result.1.2)]))) <$>
    (simulateQ actual ((simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK))) ((controller query).run before.1.1)).run [])).run before.1.2

omit primitive in
private theorem trace_erases (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A) (log : List (Event n)) :
    Prod.fst <$> (simulateQ (traceImpl frontEvent) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _

/-- Dropping only the actual typed block log recovers the literal actual unfiltered frontend callback and its complete source state. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)) :
    Prod.map id Prod.fst <$>
      (masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before =
      (evaluate actual (controller query)).run before.1 := by
  have raw := congrArg (fun tree => (simulateQ actual tree).run before.1.2) (trace_erases ((controller query).run before.1.1) [])
  have mapped := congrArg (Functor.map (fun result => (result.1.1,(result.1.2,result.2)))) raw
  simpa only [masked, evaluate, StateT.run, simulateQ_map, map_apply, Functor.map_map, Prod.map_def, id_eq] using mapped
/-- The complete adaptive block logger erases to the original actual frontend program and complete source state. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)) :
    Prod.map id Prod.fst <$>
      (simulateQ (masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run before =
      (simulateQ (fun query => evaluate actual (controller query)) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before

/-- The retained actual tag determines its original source seal allowance; every selected seal still follows its hidden demand. -/
def GoodBlock (selectedSlot : Nat) (block : Block n) : Prop :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Good selectedSlot none block.2 ∧
    block.2.countP Event.isSeal ≤ (if isBuild block.1 then 1 else 0)

/-- Each actually reached callback appends its own tag and a source-valid sublog to the retained actual block list. -/
theorem query_good (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)))
    (supported : result ∈ support ((masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before)) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block := by
  simp only [masked, StateT.run, support_map] at supported
  obtain ⟨raw, possible, rfl⟩ := supported
  have traced : raw.1 ∈ Traces frontEvent ((controller query).run before.1.1) := by
    apply OracleComp.support_simulateQ_run'_subset actual _ before.1.2
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst possible
  have fresh := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.handler_block
    keyView failure allocation erased helper sign writer selectedSlot knownKeys placeholder setup checks wire mldsa selectedOwner selectedAccept publicPrekey
    reserveRegistration reservePeer reserveFrame query before.1.1 raw.1 traced
  intro block member
  rcases List.mem_append.mp member with old | new
  · exact oldGood block old
  · rw [List.mem_singleton] at new
    rw [new]
    exact fresh

private theorem program_good_of (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : A × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)))
    (supported : result ∈ support ((simulateQ (masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run before)) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact oldGood
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, first, later⟩ := supported
    exact ih middle.1 middle.2
      (query_good setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query before oldGood middle first) later

/-- Every block retained by the complete actual adaptive frontend execution has its own source-valid tag and seal allowance. -/
theorem program_good (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState)
    (result : A × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)))
    (supported : result ∈ support ((simulateQ (masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run (before,[]))) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block :=
  program_good_of setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (before,[]) (fun _ member => by cases member) result supported

/-- The actual block observer preserves the constructed eager source image internally, including optional source failures. -/
theorem query_image (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (log : List (Block n))
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)))
    (supported : result ∈ support ((masked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log))) :
    ∃ after : State n KemSK ProviderState, result.2.1.2 = embed (table selectedSlot key knownKeys nonces) after := by
  have original : (result.1,result.2.1) ∈ support ((evaluate actual (controller query)).run
      (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
    rw [← query_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log), support_map]
    exact Set.mem_image_of_mem (Prod.map id Prod.fst) supported
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_image
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces query localState before (result.1,result.2.1) original

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.GoodBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.GoodBlock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.program_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.program_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_image
