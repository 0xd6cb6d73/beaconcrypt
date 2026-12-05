-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)

/-- Private indexed handler: Low stamps each inner typed Accept; other calls preserve their exact actual Word execution. -/
noncomputable def service : QueryImpl Indexed (StateT (WordState × List Entry) ProbComp)
  | .inl (.inl (_, low)) => fun before =>
    (fun result => ((result.1, result.2.1.2), (result.2.1.1, result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts) (fun state : WordState × Obs => state.1.2) typedSource)
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run ((before.1, []), before.2)
  | query => fun before =>
    (fun result => (result.1, (result.2, before.2 ++ RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions
      before.1.1.1.1.1.parsedAccepts before.1.2 result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasing the sidecar gives exactly the existing indexed Word callback in every route. -/
theorem query_erase (query : (Indexed).Domain) (before : WordState × List Entry) :
    Prod.map id Prod.fst <$> (service configuration created credential selected pairs publicKey challenge candidate exposed query).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before.1 := by
  cases query with
  | inl q => cases q with
    | inl q =>
      rcases q with ⟨ordinal, low⟩
      simpa only [service, StateT.run, Functor.map_map, Prod.map_def, id_eq,
        RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord] using
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase configuration created credential selected pairs publicKey challenge candidate exposed low before.1 [] before.2
    | inr q => simp [service, StateT.run, Functor.map_map, Prod.map_def]
  | inr q => simp [service, StateT.run, Functor.map_map, Prod.map_def]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Arbitrary adaptive indexed clients see the exact original replies and source state after sidecar erasure. -/
theorem program_erase {Value : Type} (work : OracleComp Indexed Value) (before : WordState × List Entry) :
    Prod.map id Prod.fst <$> (simulateQ (service configuration created credential selected pairs publicKey challenge candidate exposed) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks) work)).run before.1 := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase configuration created credential selected pairs publicKey challenge candidate exposed) work before




omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Position alignment for a private observer around any single append-only source execution. -/
theorem carry_aligned {Value : Type} (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (execution : ProbComp (Value × WordState))
    (prior : before.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = before.1.2.retained)
    (suffixLaw : ∀ actual ∈ support execution, ∃ suffix, actual.2.2.retained = before.1.2.retained ++ suffix)
    (called : result ∈ support ((fun actual => (actual.1, (actual.2, before.2 ++
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions before.1.1.1.1.1.parsedAccepts before.1.2 actual.2.2))) <$> execution)) :
    result.2.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = result.2.1.2.retained := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  subst result
  obtain ⟨suffix, appended⟩ := suffixLaw actual reached
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.append_aligned _ _ _ before.2 prior suffix appended

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every indexed Low/Get/Post/reveal callback preserves the ordered sidecar-to-receipt correspondence. -/
theorem query_aligned (query : (Indexed).Domain) (before : WordState × List Entry)
    (result : (Indexed).Range query × (WordState × List Entry))
    (prior : before.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = before.1.2.retained)
    (called : result ∈ support ((service configuration created credential selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = result.2.1.2.retained := by
  cases query with
  | inl q => cases q with
    | inl q =>
      rcases q with ⟨ordinal, low⟩
      simp only [service, StateT.run] at called
      obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
      subst result
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_aligned configuration created credential
        selected pairs publicKey challenge candidate exposed low ((before.1, []), before.2) actual.2 actual.1 prior reached
    | inr q =>
      apply carry_aligned before result _ prior ?_ called
      intro actual reached
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix modelService
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inr q))) before.1 actual reached
  | inr q =>
    apply carry_aligned before result _ prior ?_ called
    intro actual reached
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix modelService
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr q)) before.1 actual reached


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- All adaptive indexed executions keep the exact receipt-position correspondence. -/
theorem program_aligned {Value : Type} (work : OracleComp Indexed Value) (before : WordState × List Entry)
    (result : Value × (WordState × List Entry))
    (prior : before.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = before.1.2.retained)
    (called : result ∈ support ((simulateQ (service configuration created credential selected pairs publicKey challenge candidate exposed) work).run before)) :
    result.2.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = result.2.1.2.retained := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (service configuration created credential selected pairs publicKey challenge candidate exposed)
    (fun state => state.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = state.1.2.retained)
    ?_ work before prior result called
  intro query current old reached call
  exact query_aligned configuration created credential selected pairs publicKey challenge candidate exposed query current reached old call

#guard_full_output_values query_erase includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase]
#guard_full_output_values program_erase includes [query_erase]
#guard_full_output_values query_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_aligned, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix]
#guard_full_output_values program_aligned includes [query_aligned]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.carry_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.carry_aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.program_aligned
