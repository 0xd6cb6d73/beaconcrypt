-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation
import BeaconcryptCore.Computational.RegistrationAgreementShared
/-! Explicit honest root callbacks retain their exact Extract input, reply and cache before the post phase. Their real branch erases to the existing source root under the existing functional HKDF equation. This local reification does not yet claim that the complete current prefix uses this callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService
open BeaconcryptCore.Refinement.ProtocolComposition
open PqxdhSecretInputKdf
open PqxdhJointDhExtractFamily (actualExtract)
open RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation (Book service)

abbrev Spec := agreement.RootKdfRequest →ₒ core.option.Option (Array Std.U8 32#usize)

structure Read where
  request : agreement.RootKdfRequest
  prk : HmacBlock
  root : RootOutput

abbrev State := Book × List Read

def Fixed (request : agreement.RootKdfRequest) : Prop := absBytes request.info = Pqxdh.INFO_PQ
instance (request : agreement.RootKdfRequest) : Decidable (Fixed request) := inferInstanceAs (Decidable (_ = _))

noncomputable def interpreter (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (extractImpl : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp)) : QueryImpl Spec (StateT State ProbComp) :=
  fun request before => if Fixed request then do
    let derived ← (service hmac extractImpl zeroSalt (absBytes request.input)).run before.1.family
    let root := expandRoot hmac derived.1
    let block := hmac.eval derived.1 rootExpandInput
    let family := { derived.2 with history := derived.2.history ++ [.publicHmac derived.1 rootExpandInput block] }
    pure (.Some (PqxdhRootTableInitialization.rootArray root),
      ((⟨family, before.1.touches⟩ : Book), before.2 ++ [⟨request, derived.1, root⟩]))
  else pure (.Some (RegistrationAgreementShared.rootResponse source.crypto request), before)

/-- The exact fixed-width source root agrees with its Extract/Expand implementation at the actual root label. -/
theorem root_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (request : agreement.RootKdfRequest) (fixed : Fixed request) :
    PqxdhRootTableInitialization.rootArray (expandRoot hmac (extract hmac (absBytes request.input))) =
      RegistrationAgreementShared.rootResponse source.crypto request := by
  apply Subtype.ext
  have equation := correct (absBytes request.input)
  simp only [Pqxdh.rootSecret] at equation
  simp only [PqxdhRootTableInitialization.rootArray, RegistrationAgreementShared.rootResponse]
  rw [fixed, equation]

/-- One real honest root records its exact source operands and two HMAC replies while preserving the existing public-touch chronology. -/
theorem real_fixed (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (request : agreement.RootKdfRequest) (fixed : Fixed request) (before : State) :
    (interpreter source hmac (actualExtract hmac) request).run before =
      let prk := extract hmac (absBytes request.input)
      let root := expandRoot hmac prk
      let block := hmac.eval prk rootExpandInput
      pure (.Some (PqxdhRootTableInitialization.rootArray root),
        ((⟨⟨before.1.family.history ++ [.publicHmac zeroSalt (absBytes request.input) prk,
            .publicHmac prk rootExpandInput block],
          before.1.family.cache.cacheQuery (absBytes request.input) prk⟩, before.1.touches⟩ : Book),
          before.2 ++ [⟨request, prk, root⟩])) := by
  have inside : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Slice zeroSalt (absBytes request.input) := ⟨rfl, by simp [absBytes]⟩
  simp only [interpreter, StateT.run, fixed, ite_true]
  have derived := RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_real hmac zeroSalt (absBytes request.input) before.1.family
  simp only [StateT.run] at derived
  rw [derived]
  simp only [inside, ite_true, pure_bind, extract, List.append_assoc, List.singleton_append]

/-- Forgetting only the honest instrumentation returns exactly the existing source callback for arbitrary incoming histories and caches. -/
theorem real_reply (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (request : agreement.RootKdfRequest) (before : State) :
    Prod.fst <$> (interpreter source hmac (actualExtract hmac) request).run before =
      pure (.Some (RegistrationAgreementShared.rootResponse source.crypto request)) := by
  by_cases fixed : Fixed request
  · rw [real_fixed source hmac request fixed before]
    simp only [map_pure, root_source source hmac correct request fixed]
  · simp only [interpreter, StateT.run, fixed, ite_false, map_pure]

/-- Every actual extracted pending-root getter supplies the fixed PQXDH label; source callers need not assume label admission. -/
theorem pending_fixed (pending : agreement.RootKdfPending) (request : agreement.RootKdfRequest)
    (requested : pending.request = .ok request) : Fixed request := by
  obtain ⟨actual, actualRequest, _input, info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines pending
  have same : actual = request := by simpa only [actualRequest, RustM.ok.injEq] using requested
  subst actual
  simp only [Fixed, info, PqxdhRefinement.absBytes_PQXDH_INFO]

/-- Public post HMAC queries use that same accumulated Extract cache and preserve every earlier honest root receipt. -/
noncomputable def publicHmac (hmac : HmacSha512)
    (extractImpl : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp))
    (key : HmacBlock) (message : Pqxdh.Bytes) : StateT State ProbComp HmacBlock := fun before =>
  (fun result => (result.1, (result.2, before.2))) <$>
    (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument hmac extractImpl key message).run before.1

/-- Real public HMAC erasure preserves the exact reply on arbitrary completed honest-root history and prior cache. -/
theorem public_real (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : State) :
    Prod.fst <$> (publicHmac hmac (actualExtract hmac) key message).run before = pure (hmac.eval key message) := by
  simpa only [publicHmac, StateT.run, Functor.map_map] using
    RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_real_reply hmac key message before.1

/-- A retained private dependency receipt names the literal pre-erasure getter request and its actual functional source root. This is an analysis receipt, never a live read capability. -/
def SourceReceipt (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : agreement.RootKdfRequest) (read : Read) : Prop :=
  read.request = request ∧ PqxdhRootTableInitialization.rootArray read.root =
    RegistrationAgreementShared.rootResponse source.crypto request

/-- A reached actual pending-root query appends one exact original request/root receipt, retaining all earlier private receipts. -/
theorem pending_reached (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (pending : agreement.RootKdfPending) (request : agreement.RootKdfRequest)
    (requested : pending.request = .ok request) (before : State)
    (result : Spec.Range request × State)
    (reached : result ∈ support ((interpreter source hmac (actualExtract hmac) request).run before)) :
    ∃ read, result.2.2 = before.2 ++ [read] ∧ SourceReceipt source request read ∧
      result.1 = .Some (RegistrationAgreementShared.rootResponse source.crypto request) := by
  have fixed := pending_fixed pending request requested
  rw [real_fixed source hmac request fixed before] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  cases reached
  refine ⟨⟨request, extract hmac (absBytes request.input), expandRoot hmac (extract hmac (absBytes request.input))⟩, rfl, ?_, ?_⟩
  · exact ⟨rfl, root_source source hmac correct request fixed⟩
  · rw [root_source source hmac correct request fixed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.real_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.real_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.real_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.real_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.public_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.public_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.pending_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService.pending_reached
