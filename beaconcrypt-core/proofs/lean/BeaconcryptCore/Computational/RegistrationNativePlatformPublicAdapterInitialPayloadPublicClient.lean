-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
/-! The new observation compiles through the unchanged public Slice mode-P interface before the existing native compiler. Per-query equations retain the actual selected Build operand, all private Finish results and the same public challenge tape. No reverse bytes-to-Slice operation or supplied whole-execution correspondence is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Spec Entry Admissible challengeEntry)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor recordOrdinary)
abbrev Surface:=RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

def network (query :OrdinarySpec.Domain):OracleComp Surface (OrdinarySpec.Range query):=
  RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply query <$>Surface.query (.inl query)

def ordinary (query :OrdinarySpec.Domain) :StateT Monitor (OracleComp Surface) (OrdinarySpec.Range query):=fun before=>
  match query with
  | .inr (.finish owner bytes)=>do
    let application :Option Pqxdh.Bytes ←Surface.query (.inl (.inr (.finish owner bytes)))
    let after:=recordOrdinary (.inr (.finish owner bytes)) application.isSome before
    pure (application.isSome,{after with application:=before.application++[(owner,application)]})
  | query=>(fun reply=>(reply,recordOrdinary query reply before)) <$>network query

def challenge (bit :Bool) (session :Nat) (left right :Slice U8) :
    StateT Monitor (OracleComp Surface) (Option PqxdhServerRegistrationPublication.Response):=fun before=>
  if !before.selected.isSome ∧Admissible left right then do
    let selected:PublicTarget:=⟨session,before.available session,before.transcript⟩
    let reply←Surface.query (.inl (.inr (.build session (some (if bit then right else left)))))
    pure (reply,{before with
      available := Function.update before.available session false
      selected := some selected
      transcript := before.transcript++[challengeEntry session left right reply]})
  else pure (none,{before with transcript:=before.transcript++[challengeEntry session left right none]})

def handler (bit :Bool) :QueryImpl Spec (StateT Monitor (OracleComp Surface))
  | .inl query=>ordinary query
  | .inr (.build session left right)=>challenge bit session left right

def compile {A :Type} (bit :Bool) (work :OracleComp Spec A) (before :Monitor:={}):OracleComp Surface (A×Monitor):=
  (simulateQ (handler bit) work).run before

/-- Every original source command has the same native mode-P query and complete private/public monitor update. -/
theorem ordinary_native (query :OrdinarySpec.Domain) (before :Monitor):
    RegistrationNativePlatformPublicAdapterInterface.compile .P ((ordinary query).run before)=
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before:=by
  cases query with
  | inl coin=>
    simp only [ordinary,network,RegistrationNativePlatformPublicAdapterInterface.compile,StateT.run,simulateQ_map,
      simulateQ_spec_query,RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery]
  | inr command=>
    cases command <;>
      simp only [ordinary,network,RegistrationNativePlatformPublicAdapterInterface.compile,StateT.run,simulateQ_map,
        simulateQ_bind,simulateQ_pure,simulateQ_spec_query,RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery]

/-- The public challenge invokes the unchanged native Build, while public refusals retain no native call. -/
theorem challenge_native (bit :Bool) (session :Nat) (left right :Slice U8) (before :Monitor):
    RegistrationNativePlatformPublicAdapterInterface.compile .P ((challenge bit session left right).run before)=
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before:=by
  by_cases admitted:!before.selected.isSome ∧Admissible left right
  · simp only [challenge,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,StateT.run,
      ite_eq_left admitted,RegistrationNativePlatformPublicAdapterInterface.compile,simulateQ_bind,
      simulateQ_spec_query,simulateQ_pure,RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery]
    rfl
  · simp only [challenge,RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,StateT.run,
      ite_eq_right admitted,RegistrationNativePlatformPublicAdapterInterface.compile,simulateQ_pure]

/-- This per-query native equality is derived from the two executable compilers. -/
theorem query_native (bit :Bool) (query :Spec.Domain) (before :Monitor):
    RegistrationNativePlatformPublicAdapterInterface.compile .P ((handler bit query).run before)=
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit query).run before:=by
  cases query with
  | inl query=>exact ordinary_native query before
  | inr query=>cases query with
    | build session left right=>exact challenge_native bit session left right before

/-- The complete adaptive public-source compiler is exactly the constructed native compiler on every continuation and monitor state. -/
theorem compile_native {A :Type} (bit :Bool) (work :OracleComp Spec A) (before :Monitor):
    RegistrationNativePlatformPublicAdapterInterface.compile .P (compile bit work before)=
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before:=by
  unfold compile RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer=>simp only [simulateQ_pure,StateT.run_pure,RegistrationNativePlatformPublicAdapterInterface.compile,simulateQ_pure]
  | query_bind query next ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    change simulateQ (RegistrationNativePlatformPublicAdapterInterface.modeAdapter .P)
      (((handler bit query).run before) >>= _) = _
    rw [simulateQ_bind]
    change RegistrationNativePlatformPublicAdapterInterface.compile .P ((handler bit query).run before) >>= _=_
    rw [query_native]
    apply bind_congr
    rintro ⟨reply,current⟩
    exact ih reply current

private theorem native_bound_iff {A :Type} (kind :Fin 14) (work :OracleComp Surface A) (cap :Nat):
    (RegistrationNativePlatformPublicAdapterInterface.compile .P work).IsQueryBoundP
      (fun query=>RegistrationNativeInterface.queryClass query=kind) cap↔
      work.IsQueryBoundP
        (fun query=>RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)=kind) cap:=by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure answer=>simp only [RegistrationNativePlatformPublicAdapterInterface.compile,simulateQ_pure,isQueryBoundP_pure]
  | query_bind query next ih=>
    simp only [RegistrationNativePlatformPublicAdapterInterface.compile,simulateQ_bind,simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter,isQueryBoundP_query_bind_iff]
    constructor
    · rintro ⟨first,rest⟩
      exact ⟨first,fun reply=>(ih reply _).mp (rest reply)⟩
    · rintro ⟨first,rest⟩
      exact ⟨first,fun reply=>(ih reply _).mpr (rest reply)⟩

/-- The literal public-source compiler retains all fourteen source command caps, including rejected challenge attempts. -/
theorem compile_bound {A :Type} (budget :PqxdhDeploymentInterface.Budget) (bit :Bool)
    (work :OracleComp Spec A) (bounded :RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before :Monitor):RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (compile bit work before):=by
  intro kind
  apply (native_bound_iff kind _ _).mp
  rw [compile_native]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound budget bit work bounded before kind

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.ordinary_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.ordinary_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.challenge_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.challenge_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.query_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.query_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_bound
