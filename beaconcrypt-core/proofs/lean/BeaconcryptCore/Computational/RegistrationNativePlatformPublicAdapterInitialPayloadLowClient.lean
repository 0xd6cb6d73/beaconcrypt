-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
/-! The public monitor can be executed over literal original source LowSpec calls. Every source reply remains available to legitimate private observation; only the named network projection is returned to the adaptive client. The challenge freezes its public receipt before the original Build and keeps None versus Some empty ordinary operands. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec SourceSpec Spec Entry Admissible challengeEntry project)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor recordOrdinary)
abbrev Low:=RegistrationNativePlatformPublicAdapterLowSpec.Spec

def recorded (query :OrdinarySpec.Domain) (actual :SourceSpec.Range query) (before :Monitor):Monitor:=
  {(recordOrdinary query (project query actual) before) with
    application:=before.application++RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply query actual}

def ordinary (query :OrdinarySpec.Domain):StateT Monitor (OracleComp Low) (OrdinarySpec.Range query):=fun before=>
  (fun actual=>(project query actual,recorded query actual before)) <$>
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery query

def challenge (bit :Bool) (session :Nat) (left right :Slice U8) :
    StateT Monitor (OracleComp Low) (Option PqxdhServerRegistrationPublication.Response):=fun before=>
  if !before.selected.isSome ∧Admissible left right then do
    let selected:PublicTarget:=⟨session,before.available session,before.transcript⟩
    let reply←RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build session (some (if bit then right else left))))
    pure (reply,{before with
      available := Function.update before.available session false
      selected := some selected
      transcript := before.transcript++[challengeEntry session left right reply]})
  else pure (none,{before with transcript:=before.transcript++[challengeEntry session left right none]})

def handler (bit :Bool) :QueryImpl Spec (StateT Monitor (OracleComp Low))
  | .inl query=>ordinary query
  | .inr (.build session left right)=>challenge bit session left right

def compile {A :Type} (bit :Bool) (work :OracleComp Spec A) (before :Monitor:={}):OracleComp Low (A×Monitor):=
  (simulateQ (handler bit) work).run before

/-- Exact original source replies update only the private application observation and projected public tape. -/
theorem ordinary_exact (query :OrdinarySpec.Domain) (before :Monitor):
    (ordinary query).run before=(fun actual=>(project query actual,recorded query actual before)) <$>
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery query:=rfl

/-- Publicly refused challenges record both alternatives and perform no source call. -/
theorem refused (bit :Bool) (session :Nat) (left right :Slice U8) (before :Monitor)
    (rejected :¬(!before.selected.isSome ∧Admissible left right)):
    (challenge bit session left right).run before=
      pure (none,{before with transcript:=before.transcript++[challengeEntry session left right none]}):=by
  simp only [challenge,StateT.run,ite_eq_right rejected]

/-- Native ordinary source calls embed unchanged into the full native interface; the secrecy commands are not used by this embedding. -/
def fullCore :QueryImpl RegistrationNativeInterface.Spec (OracleComp RegistrationNativeInterface.FullSpec):=
  fun query=>RegistrationNativeInterface.FullSpec.query (.inl query)

def native :QueryImpl Low (OracleComp RegistrationNativeInterface.FullSpec):=
  fullCore ∘ₛRegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter

/-- Literal original source calls and mode-P native calls have the same complete public/private monitor update. -/
theorem ordinary_native (query :OrdinarySpec.Domain) (before :Monitor):
    simulateQ native ((ordinary query).run before)=
      RegistrationNativeInterface.asModeO .P
        ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before):=by
  cases query with
  | inl coin=>
    simp only [ordinary,native,recorded,StateT.run,simulateQ_map,QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,RegistrationNativePlatformPublicAdapterInterface.adapter,
      fullCore,RegistrationNativeInterface.asModeO,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery,
      simulateQ_map,simulateQ_spec_query,RegistrationNativeInterface.observeFull,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply,
      List.append_nil,Functor.map_map]
    rfl
  | inr command=>
    cases command <;>
      simp only [ordinary,native,recorded,StateT.run,QueryImpl.apply_compose,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,RegistrationNativePlatformPublicAdapterInterface.adapter,
        fullCore,RegistrationNativeInterface.asModeO,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery,
        simulateQ_bind,simulateQ_pure,simulateQ_spec_query,RegistrationNativeInterface.observeFull,
        RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply,
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply,
        PqxdhDeploymentInterface.project,RegistrationNativeInterface.eraseCommand,List.append_nil,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary,
        ←bind_pure_comp,bind_assoc,pure_bind]
    all_goals rfl

/-- The private choice reaches the same unchanged native Build; malformed/repeated challenges remain source-neutral. -/
theorem challenge_native (bit :Bool) (session :Nat) (left right :Slice U8) (before :Monitor):
    simulateQ native ((challenge bit session left right).run before)=
      RegistrationNativeInterface.asModeO .P
        ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before):=by
  by_cases admitted:!before.selected.isSome ∧Admissible left right
  · simp only [challenge,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,StateT.run,
      ite_eq_left admitted,native,RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      simulateQ_bind,simulateQ_spec_query,simulateQ_pure,QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,RegistrationNativePlatformPublicAdapterInterface.adapter,
      fullCore,RegistrationNativeInterface.asModeO,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      RegistrationNativeInterface.observeFull,RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentInterface.project]
    rfl
  · simp only [challenge,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,StateT.run,
      ite_eq_right admitted,RegistrationNativeInterface.asModeO,simulateQ_pure]

/-- The direct original-source compiler and the native private-application compiler agree for each adaptive query. -/
theorem query_native (bit :Bool) (query :Spec.Domain) (before :Monitor):
    simulateQ native ((handler bit query).run before)=
      RegistrationNativeInterface.asModeO .P
        ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit query).run before):=by
  cases query with
  | inl query=>exact ordinary_native query before
  | inr query=>cases query with
    | build session left right=>exact challenge_native bit session left right before

/-- The full adaptive original-source program, including every private legitimate application result, is exactly the constructed native observation program. -/
theorem compile_native {A :Type} (bit :Bool) (work :OracleComp Spec A) (before :Monitor):
    simulateQ native (compile bit work before)=
      RegistrationNativeInterface.asModeO .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before):=by
  unfold compile RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer=>simp only [simulateQ_pure,StateT.run_pure,RegistrationNativeInterface.asModeO,simulateQ_pure]
  | query_bind query next ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    change simulateQ native ((handler bit query).run before) >>= _=_
    rw [query_native]
    simp only [RegistrationNativeInterface.asModeO,simulateQ_bind]
    apply bind_congr
    rintro ⟨reply,current⟩
    exact ih reply current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.query_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.query_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile_native
