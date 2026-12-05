-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
/-! A complete high private-application interface retains the actual legacy test/fresh ledger below the Rust result layer. Every ordinary source reply is recorded privately before its public projection; the initial challenge records the actual selected Build only in that private ledger, while its public receipt contains both alternatives. Test/fresh use the original native ledger controller and actual canonical source coins/sends. Reads disclose only current source fields and retain exact source-prefix timing. This is an operational construction, not a forward-secrecy claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note tick)
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformSdkReification (Backend)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P EventP A Reader Response : Type} {source : RegistrationNativeMldsa.Source}


abbrev ApplicationSpec := RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec +
  RegistrationNativePlatformPublicAdapterInterface.SecrecySpec
abbrev Spec := ApplicationSpec + RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

structure Entry (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  query : (Spec (source := source) (KemSK := KemSK)).Domain
  reply : (Spec (source := source) (KemSK := KemSK)).Range query

structure Private (source : RegistrationNativeMldsa.Source) (KemSK R : Type) where
  initial : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R := {}
  ledger : RegistrationNativeLedger.State := RegistrationNativeLedger.empty
  history : History source KemSK := ⟨0, []⟩
  reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK) := []
  clock : Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock := none
  transcript : List (Entry source KemSK) := []

abbrev Platform (source : RegistrationNativeMldsa.Source) (KemSK R P : Type) := P × Private source KemSK R

variable (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
variable (sourceImpl : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R P))

noncomputable def inspect : M n KemSK R (Platform source KemSK R P) (P × Private source KemSK R) :=
  fun objects => ⟨fun before => pure (.ok (before.2, objects), before)⟩

noncomputable def sourceStep (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    M n KemSK R (Platform source KemSK R P) (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  RegistrationNativePlatformPublicAdapterTraceLift.observe (sourceImpl query)
    (fun _ _ previous => { previous with history := tick previous.history }) id

/-- Internal test/fresh callbacks execute the same actual source query once and erase only the private high instrumentation. -/
theorem source_step_erase (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> run (sourceStep sourceImpl query) before =
      run (sourceImpl query) (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  have erased := RegistrationNativePlatformPublicAdapterTraceLift.observe_erase (sourceImpl query)
    (fun _ _ (previous : Private source KemSK R) => { previous with history := tick previous.history }) id before
  have mapped := RegistrationNativePlatformPublicAdapterTraceLift.run_map id (sourceImpl query)
    (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)
  simpa only [sourceStep, id_map] using erased.trans mapped.symm

private def nativeReply (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query) :
    RegistrationNativeInterface.Spec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) := by
  cases query with
  | inl coin => exact actual
  | inr command => cases command <;> exact actual

noncomputable def recordOrdinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query) (objects : Objects R)
    (previous : Private source KemSK R) : Private source KemSK R :=
  { previous with
    initial := RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.recordOrdinary query actual objects previous.initial
    ledger := RegistrationNativeLedger.record previous.ledger
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), nativeReply query actual⟩
    history := tick previous.history
    transcript := previous.transcript ++ [⟨.inl (.inl (.inl query)),
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual⟩] }

noncomputable def ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) :
    M n KemSK R (Platform source KemSK R P)
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query) :=
  RegistrationNativePlatformPublicAdapterTraceLift.observe (sourceImpl (.inl query))
    (recordOrdinary query) (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query)

noncomputable def markChallenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : P × Private source KemSK R) (objects : Objects R) : Private source KemSK R :=
  { before.2 with
    initial := RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch session left right bit objects before.2.initial
    clock := some ⟨before.2.history.position,
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan (sourceLog before.1)).position,
      session, left.length⟩ }

noncomputable def recordChallenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (actual : Option PqxdhServerRegistrationPublication.Response) (objects : Objects R)
    (current : Private source KemSK R) : Private source KemSK R :=
  { current with
    initial := RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right actual) objects current.initial
    ledger := RegistrationNativeLedger.record current.ledger
      ⟨.inl (.inr (.build session (some (TranscriptAuthParts.absSlice (if bit then right else left))))), actual⟩
    history := tick current.history
    transcript := current.transcript ++ [⟨.inl (.inl (.inr (.build session left right))), actual⟩] }

noncomputable def refuseChallenge (session : Nat) (left right : Slice U8) (objects : Objects R)
    (current : Private source KemSK R) : Private source KemSK R :=
  { current with
    initial := RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none) objects current.initial
    history := tick current.history
    transcript := current.transcript ++ [⟨.inl (.inl (.inr (.build session left right))), none⟩] }

noncomputable def challenge (bit : Bool) (session : Nat) (left right : Slice U8) :
    M n KemSK R (Platform source KemSK R P) (Option PqxdhServerRegistrationPublication.Response) := do
  let previous ← inspect (source := source)
  if !previous.2.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then
    RegistrationNativePlatformPublicAdapterTraceLift.annotate (fun objects _ => markChallenge sourceLog bit session left right previous objects)
    RegistrationNativePlatformPublicAdapterTraceLift.observe
      (sourceImpl (.inl (.inr (.build session (some (if bit then right else left))))))
      (recordChallenge bit session left right) id
  else do
    RegistrationNativePlatformPublicAdapterTraceLift.annotate (refuseChallenge session left right)
    pure none

noncomputable def secrecyProgram (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : RegistrationNativeLedger.State) :
    OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) :=
  simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query))).run before)

noncomputable def secrecy (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) :
    M n KemSK R (Platform source KemSK R P) (Option RawCtxSourceSend.Encrypted) := do
  let previous ← inspect (source := source)
  let result ← simulateQ (sourceStep sourceImpl) (secrecyProgram crypto codec serverKid bounds query previous.2.ledger)
  RegistrationNativePlatformPublicAdapterTraceLift.annotate (fun _ current =>
    { current with ledger := result.2, transcript := current.transcript ++ [⟨.inl (.inr query), result.1⟩] })
  pure result.1

noncomputable def readOperation (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request) :
    M n KemSK R (Platform source KemSK R P) (Option (Secret source KemSK)) :=
  fun objects => ⟨fun before =>
    let reply := RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request objects
    let current := before.2.2
    pure (.ok (reply, objects), before.1, before.2.1,
      { current with
        history := note request reply current.history
        reads := current.reads ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
          sourceLog request reply (before.2.1, current.history)]
        transcript := current.transcript ++ [⟨.inr request, reply⟩] })⟩

noncomputable def interpreter (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (M n KemSK R (Platform source KemSK R P))
  | .inl (.inl (.inl query)) => ordinary sourceImpl query
  | .inl (.inl (.inr (.build session left right))) => challenge sourceLog sourceImpl bit session left right
  | .inl (.inr query) => secrecy sourceImpl crypto codec serverKid bounds query
  | .inr request => readOperation sourceLog view views request

/-- An ordinary high query hides application output only after recording the literal full source reply in its private legacy ledger. -/
theorem ordinary_receipt (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P))
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query)
    (objects : Objects R) (after : Backend n KemSK × Platform source KemSK R P)
    (supported : (.ok (reply, objects), after) ∈ support (run (ordinary sourceImpl query) before)) :
    ∃ actual,
      (.ok (actual, objects), after.1, after.2.1) ∈ support (run (sourceImpl (.inl query))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)) ∧
      reply = RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual ∧
      after.2.2.ledger = RegistrationNativeLedger.record before.backend.2.2.ledger
        ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), nativeReply query actual⟩ := by
  rw [ordinary, RegistrationNativePlatformPublicAdapterTraceLift.run_observe, support_map] at supported
  obtain ⟨⟨outcome, backend⟩, actual, same⟩ := supported
  cases outcome with
  | fail error => cases same
  | div => cases same
  | ok value =>
    rcases value with ⟨value, current⟩
    cases same
    exact ⟨value, actual, rfl, rfl⟩

/-- The ordinary public source behavior is the exact private-application projection of the original source operation, including failure and divergence. -/
theorem ordinary_erase (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> run (ordinary sourceImpl query) before =
      RegistrationNativePlatformPublicAdapterTraceLift.projectOutcome
        (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query) <$>
        run (sourceImpl (.inl query)) (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.observe_erase _ _ _ _

/-- Every private test/fresh inner computation uses the exact original native ledger controller and canonical public-adapter lowering. -/
theorem secrecy_inner_erase (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) (ledger : RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (simulateQ (sourceStep sourceImpl) (secrecyProgram crypto codec serverKid bounds query ledger)) before =
      run (simulateQ sourceImpl (secrecyProgram crypto codec serverKid bounds query ledger))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.program (sourceStep sourceImpl) sourceImpl
    (source_step_erase sourceImpl) _ before

private theorem inspect_run (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    run (inspect (source := source)) before = pure (.ok (before.backend.2, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend) := rfl

/-- Test/fresh retain every inner source effect and private clock, then install precisely the legacy controller's returned ledger. -/
theorem secrecy_run (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    run (secrecy sourceImpl crypto codec serverKid bounds query) before =
      (fun result => match result.1 with
        | .ok ((reply, ledger), objects) => (.ok (reply, objects), result.2.1, result.2.2.1,
            { result.2.2.2 with ledger := ledger, transcript := result.2.2.2.transcript ++ [⟨.inl (.inr query), reply⟩] })
        | .fail error => (.fail error, result.2)
        | .div => (.div, result.2)) <$>
      run (simulateQ (sourceStep sourceImpl) (secrecyProgram crypto codec serverKid bounds query before.backend.2.2.ledger)) before := by
  rw [secrecy, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, inspect_run, pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨outcome, backend⟩
  cases outcome with
  | fail error | div => rfl
  | ok value =>
    rcases value with ⟨⟨reply, ledger⟩, objects⟩
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate, pure_bind]
    rfl

/-- Removing private high instrumentation leaves the literal original test/fresh source computation and its actual reply. -/
theorem secrecy_erase (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> run (secrecy sourceImpl crypto codec serverKid bounds query) before =
      RegistrationNativePlatformPublicAdapterTraceLift.projectOutcome Prod.fst <$>
        run (simulateQ sourceImpl (secrecyProgram crypto codec serverKid bounds query before.backend.2.2.ledger))
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [secrecy_run, Functor.map_map]
  have erased := congrArg (Functor.map (RegistrationNativePlatformPublicAdapterTraceLift.projectOutcome Prod.fst))
    (secrecy_inner_erase sourceImpl crypto codec serverKid bounds query before.backend.2.2.ledger before)
  rw [Functor.map_map] at erased
  rw [← erased]
  congr 1
  funext result
  rcases result with ⟨outcome, backend⟩
  cases outcome <;> rfl

/-- Admission uses only the original public unused/equal-nonempty guard and freezes its witness before the literal selected Build. Every source outcome retains that witness. -/
theorem challenge_admitted_run (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P))
    (admitted : !before.backend.2.2.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    run (challenge sourceLog sourceImpl bit session left right) before =
      (fun result => match result.1 with
        | .ok (reply, objects) => (.ok (reply, objects), result.2.1, result.2.2,
            recordChallenge bit session left right reply objects
              (markChallenge sourceLog bit session left right before.backend.2 (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)))
        | .fail error => (.fail error, result.2.1, result.2.2,
            markChallenge sourceLog bit session left right before.backend.2 (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before))
        | .div => (.div, result.2.1, result.2.2,
            markChallenge sourceLog bit session left right before.backend.2 (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before))) <$>
      run (sourceImpl (.inl (.inr (.build session (some (if bit then right else left))))))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [challenge, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, inspect_run, pure_bind]
  dsimp only
  rw [ite_eq_left admitted, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
    RegistrationNativePlatformPublicAdapterTraceLift.run_annotate, pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterTraceLift.run_observe]
  simp only [RegistrationNativePlatformPublicAdapterSourceRuntime.join_objects]
  dsimp only [RegistrationNativePlatformPublicAdapterSourceRuntime.join,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
    RegistrationNativePlatformPublicAdapterTraceLift.eraseStore]
  congr 1
  funext result
  rcases result with ⟨outcome, backend⟩
  cases outcome <;> rfl

/-- Rejection records the attempted high command, changes no ledger or source object and invokes no Build callback. -/
theorem challenge_rejected_run (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P))
    (rejected : ¬ (!before.backend.2.2.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    run (challenge sourceLog sourceImpl bit session left right) before =
      pure (.ok (none, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend.1, before.backend.2.1,
        refuseChallenge session left right (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) := by
  rw [challenge, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, inspect_run, pure_bind]
  dsimp only
  rw [ite_eq_right rejected, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
    RegistrationNativePlatformPublicAdapterTraceLift.run_annotate, pure_bind]
  rfl

/-- Terminal source failure or divergence retains the complete actual pre-Build selected receipt and source-prefix clock; it does not discard target eligibility input. -/
theorem challenge_stopping_receipt (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P))
    (admitted : !before.backend.2.2.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : RustM (Option PqxdhServerRegistrationPublication.Response × Objects R) × (Backend n KemSK × Platform source KemSK R P))
    (supported : result ∈ support (run (challenge sourceLog sourceImpl bit session left right) before))
    (stopped : ∀ value objects, result.1 ≠ .ok (value, objects)) :
    result.2.2.2 = markChallenge sourceLog bit session left right before.backend.2
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) := by
  rw [challenge_admitted_run sourceLog sourceImpl bit session left right before admitted, support_map] at supported
  obtain ⟨⟨outcome, backend⟩, _actual, same⟩ := supported
  cases outcome with
  | fail error | div => cases same; rfl
  | ok value =>
    rcases value with ⟨value, objects⟩
    cases same
    exact (stopped value objects rfl).elim

/-- Every attempted selected-field read records its literal source reply and genuine callback prefix while preserving both the source objects and actual legacy ledger. -/
theorem read_run (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK R P)) :
    run (readOperation sourceLog view views request) before =
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)
      pure (.ok (reply, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend.1, before.backend.2.1,
        { before.backend.2.2 with
          history := note request reply before.backend.2.2.history
          reads := before.backend.2.2.reads ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
            sourceLog request reply (before.backend.2.1, before.backend.2.2.history)]
          transcript := before.backend.2.2.transcript ++ [⟨.inr request, reply⟩] }) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.source_step_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.source_step_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_inner_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_inner_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_admitted_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_admitted_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_rejected_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_rejected_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_stopping_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_stopping_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.read_run
