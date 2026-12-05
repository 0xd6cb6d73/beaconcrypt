-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService

/-! The actual non-CTX source dictionary keeps all native/provider/World/cache fields. Its projection removes only component bookkeeping that these literal callbacks cannot inspect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary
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

abbrev Spec (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK + PqxdhRecordLiftInterface.WorldSpec n

def embedding : QueryImpl (Spec n KemSK) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend query
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world query

noncomputable def actual : QueryImpl (Spec n KemSK) (StateT (Source n KemSK ProviderState) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    (embedding query)

noncomputable def native : QueryImpl (Spec n KemSK) (StateT (View n KemSK ProviderState) ProbComp) := fun query before =>
  Prod.map id view <$> (actual setup codec route wire sign seed scalar candidate provider key query).run (restore before)

/-- Every actual backend/public World leaf depends on the component cache alone, retaining all source native/provider and World fields. -/
theorem query_source (query : (Spec n KemSK).Domain) (before : Source n KemSK ProviderState) :
    Prod.map id view <$> (actual setup codec route wire sign seed scalar candidate provider key query).run before =
      (native setup codec route wire sign seed scalar candidate provider key query).run (view before) := by
  cases query with
  | inl query =>
    simp only [native, actual, embedding, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual,
      StateT.run, Functor.map_map, view, restore, Prod.map, id_eq]
  | inr query =>
    simp only [native, actual, embedding, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.actual,
      StateT.run, Functor.map_map, view, restore, Prod.map, id_eq]

/-- Complete adaptive public-prefix work preserves every native state and shared cache outcome while projecting only unused component bookkeeping. -/
theorem program_source {X : Type} (work : OracleComp (Spec n KemSK) X) (before : Source n KemSK ProviderState) :
    Prod.map id view <$> (simulateQ (actual setup codec route wire sign seed scalar candidate provider key) work).run before =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider key) work).run (view before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ view
    (query_source setup codec route wire sign seed scalar candidate provider key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.program_source
