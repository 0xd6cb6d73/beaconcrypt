-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceKem
/-! Actual warm Word interpreter provenance under a constructed full-support closure. This is a reachability argument retaining the exact open source state, not a probability or game replacement. The only private KEM transitions are the genuine indexed provider queries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordInterpreter (State Provider)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
private instance sampleRange (query : Combined.Domain) : SampleableType (Combined.Range query) := by
  cases query with
  | inl query => cases query <;> infer_instance
  | inr head => infer_instance
noncomputable def fullOuter : QueryImpl Combined ProbComp := uniformSampleImpl
theorem full_support {X : Type} (work : OracleComp Combined X) :
    support (simulateQ fullOuter work) = support work := uniformSampleImpl.support_simulateQ work

private theorem coins_support_subset {X : Type} (work : ProbComp X) :
    support (simulateQ RegistrationNativeSecretWordService.coins work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simpa only [simulateQ_pure, support_pure] using (Set.Subset.refl ({value} : Set X))
  | query_bind query next ih =>
    intro value actual
    rw [simulateQ_query_bind] at actual
    obtain ⟨reply, _called, rest⟩ := (mem_support_bind_iff _ _ _).mp actual
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query query reply, ih reply rest⟩

variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
    (provider : Provider KemSK)
local notation "native" => RegistrationNativeSecretWordInterpreter.handler (n := n) setup wire route sign input inside provider

/-- The constructed closed interpreter retains every source Word/KEM/ordinary state coordinate. -/
noncomputable def closed : QueryImpl (RegistrationNativeSecretWordInterface.Spec n KemSK)
    (StateT (State n KemSK) ProbComp) := fullOuter.mapStateTBase native

/-- Closing the actual interpreter preserves exactly its complete syntactic reachability, rather than supplying a caller source law. -/
theorem query_support (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain) (before : State n KemSK) :
    support ((closed setup wire route sign input inside provider query).run before) =
      support ((native query).run before) := by
  change support (simulateQ fullOuter ((native query).run before)) = _
  exact full_support _

/-- The actual native leaves derive all provider provenance fields required by accepted-token/owner proofs. -/
theorem contract : RegistrationNativePlatformLorSourceKem.Contract
    (closed (n := n) setup wire route sign input inside provider) (fun state => state.kem) input provider := by
  constructor
  · intro message before result supported
    rw [query_support, RegistrationNativeSecretWordInterpreter.prepare_run] at supported
    obtain rfl := (mem_support_pure_iff _ _).mp supported
    exact ⟨rfl, rfl⟩
  · intro query before result supported
    rw [query_support, RegistrationNativeSecretWordInterpreter.kem_run, support_map] at supported
    obtain ⟨value, called, rfl⟩ := supported
    exact coins_support_subset _ called
  · intro query ordinary before result supported
    rw [query_support] at supported
    rcases query with (message | (message | common) | routed) | record
    all_goals simp only [RegistrationNativePlatformLorSourceKem.NoRouted] at ordinary
    all_goals simp only [RegistrationNativeSecretWordInterpreter.handler, RegistrationNativeSecretWordInterpreter.roots,
      RegistrationNativeSecretWordInterpreter.ordinary, StateT.run, support_map] at supported
    all_goals obtain ⟨value, _called, rfl⟩ := supported
    all_goals rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.fullOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.fullOuter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.full_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.full_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.closed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.query_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.query_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.contract
