-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary

/-! The actual non-CTX source dictionary keeps all native/provider/World/cache fields. Its projection removes only component bookkeeping that these literal callbacks cannot inspect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage (normalize)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (project world)
variable {n : Nat} {ι KemSK ProviderState Reader Response Auxiliary : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary (Spec embedding native)

def backend : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK) (OracleComp (Spec n KemSK)) :=
  fun query => (Spec n KemSK).query (.inl query)
def world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (OracleComp (Spec n KemSK)) := fun query => (Spec n KemSK).query (.inr query)

def original : QueryImpl (RegistrationNativePublicFrontend.Spec n KemSK) (OracleComp (Spec n KemSK))
  | .inl (.inl message) => backend (.inl ⟨.inl (.inl message), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inl (.inr (.inl (.inl _message))) => pure none
  | .inl (.inr (.inl (.inr common))) => backend (.inl ⟨.inl (.inr (.inl (.inr common))), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inl (.inr (.inr query)) => backend (.inl ⟨.inl (.inr (.inr query)), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inr query => backend (.inl ⟨.inr query, by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)

def lower : QueryImpl (RegistrationNativePlatformPublicFrontend.Spec n KemSK) (OracleComp (Spec n KemSK))
  | .inl query => original query
  | .inr coin => simulateQ world (PqxdhRecordLiftInterface.coinLift coin)

def preparation (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK) (OracleComp (Spec n KemSK))
  | ⟨.inl message, _⟩ => match ordinaryScalar with
      | none => original (.inl (.inl message))
      | some scalar => match RegistrationNativeLocalMessage.materialize setup.joint setup.dh scalar message with
          | none => pure none
          | some message => original (.inl (.inl message))
  | ⟨.inr (.inl (.inl _message)), excluded⟩ => False.elim (excluded trivial)
  | ⟨.inr (.inl (.inr common)), _⟩ => original (.inl (.inr (.inl (.inr common))))
  | ⟨.inr (.inr kem), _⟩ => simulateQ (fun routed => original (.inl (.inr (.inr routed)))) (RegistrationNativeKemRouting.route false kem)

/-- The exact original source frontend embedding uses backend/public-World services exclusively. -/
theorem original_embedding (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) :
    simulateQ embedding (original query) = RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original query := by
  rcases query with (message | ((message | common) | kem)) | query
  all_goals simp only [original, backend, simulateQ_spec_query, simulateQ_pure, embedding,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend]

/-- Forwarded original source coins retain their exact World branch in the public-prefix compiler. -/
theorem lower_embedding (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) :
    simulateQ embedding (lower query) = RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower query := by
  cases query with
  | inl query => exact original_embedding query
  | inr coin =>
    simp only [lower, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      PqxdhRecordLiftInterface.coinLift, world, simulateQ_spec_query, embedding]

/-- Actual scalar preparation, opaque KEM routing and authentication use the same literal source queries, with no material reply in their prefix interface. -/
theorem preparation_embedding (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain) :
    simulateQ embedding (preparation setup ordinaryScalar query) =
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ordinaryScalar query := by
  rcases query with ⟨query, excluded⟩
  rcases query with message | ((message | common) | kem)
  · cases ordinaryScalar with
    | none => exact original_embedding (.inl (.inl message))
    | some scalar =>
      cases realized : RegistrationNativeLocalMessage.materialize setup.joint setup.dh scalar message with
      | none => simp only [preparation, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix, realized, simulateQ_pure]
      | some message => simpa only [preparation, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix, realized] using original_embedding (.inl (.inl message))
  · exact (excluded trivial).elim
  · exact original_embedding (.inl (.inr (.inl (.inr common))))
  · simp only [preparation, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun handler => simulateQ handler (RegistrationNativeKemRouting.route false kem))
    funext routed
    exact original_embedding (.inl (.inr (.inr routed)))

private theorem preparation_program (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) {X : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK) X) :
    simulateQ embedding (simulateQ (preparation setup ordinaryScalar) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ordinaryScalar) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  exact preparation_embedding setup ordinaryScalar query

private theorem lower_program {X : Type} (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X) :
    simulateQ embedding (simulateQ lower work) =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  exact lower_embedding query

private theorem actual_program {X : Type} (work : OracleComp (Spec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.actual setup codec route wire sign seed scalar candidate provider key) work =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ embedding work) := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

/-- Every complete original public-prefix controller factors through the same actual native/backend/World/cache dictionary, including all terminal outcomes. -/
theorem program_source {X : Type} (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X)
    (before : Source n KemSK ProviderState) :
    Prod.map id view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider key) (simulateQ lower work)).run (view before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.program_source
    setup codec route wire sign seed scalar candidate provider key (simulateQ lower work) before
  rw [actual_program, lower_program] at actual
  exact actual

/-- The complete literal Finish preparation prefix preserves the same native/provider, World and cache states for arbitrary authentication replies and source scalar handling. -/
theorem preparation_source (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) {X : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK) X)
    (before : Source n KemSK ProviderState) :
    Prod.map id view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ordinaryScalar) work)).run before =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider key) (simulateQ (preparation setup ordinaryScalar) work)).run (view before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.program_source
    setup codec route wire sign seed scalar candidate provider key (simulateQ (preparation setup ordinaryScalar) work) before
  rw [actual_program, preparation_program] at actual
  exact actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.original_embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.original_embedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower_embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower_embedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation_embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation_embedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation_source
