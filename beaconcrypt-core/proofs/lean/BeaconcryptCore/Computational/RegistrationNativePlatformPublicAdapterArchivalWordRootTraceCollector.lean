-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
/-! Actual private collector occurrences project to the same original root requests, pre-call native/provider state and real Extract/Expand receipts as the Word trace. Callback clocks remain in the collector, so the comparison does not reconstruct occurrence ancestry from equal root outputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalRootService (Fixed)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I KemSK E P Value : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev Base := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev Collected := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def read (hmac : HmacSha512) (entry : Collected (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Option (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead
      (Native (n := n) (source := source) (P := P)) KemSK) :=
  if Fixed entry.request then
    let prk := extract hmac (absBytes entry.request.input)
    some ⟨entry.before.1, ⟨entry.request, prk, expandRoot hmac prk⟩, entry.reply⟩
  else none

def project (hmac : HmacSha512) (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
    Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) :=
  (before.1.1.1, (before.1.1.2, before.2.roots.filterMap (read hmac)))

/-- Each collected root occurrence projects its literal pre-call native/provider state and original request, with the actual same reply and genuine real Extract/Expand receipt. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (request : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
      Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) request).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate request).run
        (project setup.hmac before) := by
  rcases request with ordinaryQuery | (rootRequest | publicQuery)
  · rcases ordinaryQuery with ambientQuery | kemQuery
    all_goals simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
      project, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta]
    all_goals rfl
  · by_cases fixed : Fixed rootRequest
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run]
      have same := RegistrationNativePlatformPublicAdapterArchivalRootService.real_fixed setup.source setup.hmac rootRequest fixed before.1.2
      simp only [StateT.run] at same
      rw [same]
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record, project, read,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
        fixed, ite_true, StateT.run, StateT.monad_pure_def, StateT.pure, Prod.map_def, id_eq,
        map_pure, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        RegistrationNativePlatformPublicAdapterArchivalRootService.root_source setup.source setup.hmac correct rootRequest fixed]
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
        RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter, project, read,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
        fixed, ite_false, StateT.run, StateT.monad_pure_def, StateT.pure, Prod.map_def, id_eq,
        map_pure, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  · have same := congrArg (Functor.map (fun reply => (reply, project setup.hmac before)))
      (RegistrationNativePlatformPublicAdapterArchivalRootService.public_real setup.hmac publicQuery.1 publicQuery.2 before.1.2)
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      project, StateT.run, StateT.monad_pure_def, StateT.pure, Functor.map_map, Prod.map_def, id_eq, map_pure] using same

/-- All adaptive root-aware source continuations preserve their exact original occurrence ancestry and complete native/provider poststate under the collector-to-private-trace projection. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
      Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate) work).run
        (project setup.hmac before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (project setup.hmac)
    (query setup correct ambient selected pairs publicKey challenge candidate) work before

/-- The private projected root names the exact captured occurrence's pre-call native/provider state, original request and actual reply. -/
theorem read_fields (hmac : HmacSha512) (entry : Collected (n := n) (source := source) (P := P) (KemSK := KemSK))
    (actual : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead (Native (n := n) (source := source) (P := P)) KemSK)
    (same : read hmac entry = some actual) :
    actual.before = entry.before.1 ∧ actual.read.request = entry.request ∧ actual.reply = entry.reply := by
  unfold read at same
  split at same
  · cases Option.some.inj same
    exact ⟨rfl, rfl, rfl⟩
  · cases same

/-- A reached private root receipt has an actual collector occurrence, retaining that occurrence's callback/clock metadata together with the original pre-call state, request and reply. -/
theorem occurrence (hmac : HmacSha512)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) × Trace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (actual : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead (Native (n := n) (source := source) (P := P)) KemSK)
    (reached : actual ∈ (project hmac before).2.2) :
    ∃ entry ∈ before.2.roots, read hmac entry = some actual ∧ actual.before = entry.before.1 ∧
      actual.read.request = entry.request ∧ actual.reply = entry.reply := by
  obtain ⟨entry, member, same⟩ := List.mem_filterMap.mp reached
  exact ⟨entry, member, same, read_fields hmac entry actual same⟩

/-- A local initial-state trace alignment composes the concrete typed Word callback with the actual collector and persistent real root Book. The relation concerns only incoming private coordinates, never an assumed whole-run equality. -/
theorem typedAccept_join (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (wordBefore : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) × Trace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (aligned : project setup.hmac before = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordBefore) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run wordBefore =
    Prod.map id (project setup.hmac) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before := by
  rw [program setup correct, aligned]
  exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source setup ambient selected pairs publicKey challenge candidate checks packet wordBefore

/-- A reached actual collector result has a same-run Word/authentication/retention receipt extension with the identical token, native/provider poststate and original occurrence trace. -/
theorem typedAccept_supported (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (wordBefore : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) × Trace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (aligned : project setup.hmac before = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordBefore)
    (result : RustM (Option Nat) × ((Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) × Trace (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before)) :
    ∃ extended, extended ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (wordBefore, receipts)) ∧
      (result.1, project setup.hmac result.2) =
        (extended.1, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.2.1) := by
  have projected : (result.1, project setup.hmac result.2) ∈ support (Prod.map id (project setup.hmac) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before) := by
    rw [support_map]
    exact Set.mem_image_of_mem (Prod.map id (project setup.hmac)) supported
  rw [program setup correct, aligned] at projected
  exact RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_supported setup ambient
    selected pairs publicKey challenge candidate checks packet wordBefore receipts (result.1, project setup.hmac result.2) projected

/-- Starting private root tracing from the same native/early-provider state derives its initial alignment, for any source clock/callback metadata and arbitrary real Book. No whole-run premise is needed. -/
theorem empty_alignment (hmac : HmacSha512) (candidate : MlKemSharedSecret)
    (native : Native (n := n) (source := source) (P := P))
    (early : RegistrationNativeSecretWordKemProvider.State KemSK) (book : Book)
    (position : Nat) (callback : Option RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (opening : Option (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book)) :
    project hmac (((native, RegistrationNativeSecretWordKemProvider.evalState candidate early), book),
      ⟨position, callback, [], opening⟩) =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac candidate (native, early, []) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.read_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.read_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.typedAccept_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.typedAccept_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.typedAccept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.typedAccept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.empty_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.empty_alignment
