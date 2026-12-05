-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
/-! An executable public monitor compiles the new initial-payload observation to the existing native mode-P interface. It retains the exact legitimate Finish application result privately, while its public tape contains both challenge alternatives and only Finish success. The monitor never reads native/source secrets. Its public token-availability accounting is a separate source invariant, not an honest-target selector. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Spec Entry Admissible challengeEntry)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget)
abbrev Native:=RegistrationNativeInterface.ModeSpec .P

abbrev nativeQuery (query :OrdinarySpec.Domain) :RegistrationNativeInterface.Query:=
  .inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)

def publicReply :(query :OrdinarySpec.Domain)→Native.Range (nativeQuery query)→OrdinarySpec.Range query
  | .inl _,reply=>reply
  | .inr (.finish _ _),reply=>reply.isSome
  | .inr (.serverRaw _),reply=>reply
  | .inr (.beaconRaw _ _),reply=>reply
  | .inr (.create _ _ _),reply=>reply
  | .inr (.bundle _),reply=>reply
  | .inr (.accept _),reply=>reply
  | .inr (.build _ _),reply=>reply
  | .inr (.hmac _ _),reply=>reply
  | .inr (.hash _),reply=>reply
  | .inr (.serverSend _ _),reply=>reply
  | .inr (.beaconSend _ _),reply=>reply

def network (query :OrdinarySpec.Domain) :OracleComp Native (OrdinarySpec.Range query):=
  publicReply query <$>Native.query (nativeQuery query)

structure Monitor where
  available :Nat→Bool:=fun _=>false
  selected :Option PublicTarget:=none
  transcript :List Entry:=[]
  application :List (Nat×Option Pqxdh.Bytes):=[]

def availability :(query :OrdinarySpec.Domain)→OrdinarySpec.Range query→(Nat→Bool)→(Nat→Bool)
  | .inr (.accept _),some session,before=>Function.update before session true
  | .inr (.build session _),_,before=>Function.update before session false
  | _,_,before=>before

def recordOrdinary (query :OrdinarySpec.Domain) (reply :OrdinarySpec.Range query) (before :Monitor) :Monitor:=
  {before with
    available := availability query reply before.available
    transcript := before.transcript++[⟨.inl query,reply⟩]}

def ordinary (query :OrdinarySpec.Domain) :StateT Monitor (OracleComp Native) (OrdinarySpec.Range query):=fun before=>
  match query with
  | .inr (.finish owner bytes)=>do
    let application :Option Pqxdh.Bytes ←Native.query (nativeQuery (.inr (.finish owner bytes)))
    let after:=recordOrdinary (.inr (.finish owner bytes)) application.isSome before
    pure (application.isSome,{after with application:=before.application++[(owner,application)]})
  | query=>(fun reply=>(reply,recordOrdinary query reply before)) <$>network query

def challenge (bit :Bool) (session :Nat) (left right :Slice U8) :
    StateT Monitor (OracleComp Native) (Option PqxdhServerRegistrationPublication.Response):=fun before=>
  if !before.selected.isSome ∧Admissible left right then do
    let selected:PublicTarget:=⟨session,before.available session,before.transcript⟩
    let reply←Native.query (nativeQuery (.inr (.build session (some (if bit then right else left)))))
    pure (reply,{before with
      available := Function.update before.available session false
      selected := some selected
      transcript := before.transcript++[challengeEntry session left right reply]})
  else pure (none,{before with transcript:=before.transcript++[challengeEntry session left right none]})

def handler (bit :Bool) :QueryImpl Spec (StateT Monitor (OracleComp Native))
  | .inl query=>ordinary query
  | .inr (.build session left right)=>challenge bit session left right

def compile {A :Type} (bit :Bool) (work :OracleComp Spec A) (before :Monitor:={}):OracleComp Native (A×Monitor):=
  (simulateQ (handler bit) work).run before

/-- Failed/replayed/other-owner Finish inputs keep exactly their legitimate application result privately and only its success bit on the public tape. -/
theorem finish (owner :Nat) (bytes :Slice U8) (before :Monitor):
    (ordinary (.inr (.finish owner bytes))).run before=(do
      let application :Option Pqxdh.Bytes ←Native.query (nativeQuery (.inr (.finish owner bytes)))
      pure (application.isSome,{(recordOrdinary (.inr (.finish owner bytes)) application.isSome before) with
        application:=before.application++[(owner,application)]})):=rfl

/-- Public refusal logs both alternatives and preserves the available-token table without a native Build call. -/
theorem refused (bit :Bool) (session :Nat) (left right :Slice U8) (before :Monitor)
    (rejected :¬(!before.selected.isSome ∧Admissible left right)):
    (challenge bit session left right).run before=
      pure (none,{before with transcript:=before.transcript++[challengeEntry session left right none]}):=by
  simp only [challenge,StateT.run,ite_eq_right rejected]

private theorem original_bound (kind :Fin 14) (query :OrdinarySpec.Domain):
    OracleComp.IsQueryBoundP (spec:=Native) (Native.query (nativeQuery query))
      (fun native=>RegistrationNativeInterface.queryClass native=kind)
      (if RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass (.inl query)=kind then 1 else 0):=by
  rw [isQueryBoundP_query_iff]
  intro counted
  change RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass (.inl query)=kind at counted
  simp only [counted,ite_true]
  decide

/-- Every ordinary call retains exactly its original command coordinate; hiding/storing replies adds no query. -/
theorem ordinary_bound (kind :Fin 14) (query :OrdinarySpec.Domain) (before :Monitor):
    ((ordinary query).run before).IsQueryBoundP
      (fun native=>RegistrationNativeInterface.queryClass native=kind)
      (if RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass (.inl query)=kind then 1 else 0):=by
  have bounded:=original_bound kind query
  cases query with
  | inl coin=>
    simpa only [ordinary,network,StateT.run,Functor.map_map,isQueryBoundP_map_iff] using bounded
  | inr command=>
    cases command <;> first
    | simpa only [ordinary,network,StateT.run,Functor.map_map,isQueryBoundP_map_iff] using bounded
    | rename_i owner bytes
      change OracleComp.IsQueryBoundP ((Native.query (nativeQuery (.inr (.finish owner bytes))) :OracleComp Native (Option Pqxdh.Bytes)) >>= _)
        (fun native=>RegistrationNativeInterface.queryClass native=kind) _
      simp only [nativeQuery,RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at bounded ⊢
      rw [isQueryBoundP_query_bind_iff]
      constructor
      · by_cases counted:RegistrationNativeInterface.queryClass
            (.inl (.inr (.finish owner (TranscriptAuthParts.absSlice bytes))))=kind
        · exact Or.inr ((isQueryBoundP_query_iff _ _ _).mp bounded counted)
        · exact Or.inl counted
      · intro application
        exact isQueryBoundP_pure _ _ _

/-- A challenge attempt adds at most one existing Build call, even when public refusal means no source call. -/
theorem challenge_bound (kind :Fin 14) (bit :Bool) (session :Nat) (left right :Slice U8) (before :Monitor):
    ((challenge bit session left right).run before).IsQueryBoundP
      (fun native=>RegistrationNativeInterface.queryClass native=kind)
      (if RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass (.inr (.build session left right))=kind then 1 else 0):=by
  by_cases admitted:!before.selected.isSome ∧Admissible left right
  · have bounded:=original_bound kind (.inr (.build session (some (if bit then right else left))))
    have sameClass:RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass (.inr (.build session left right))=
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass
          (.inl (.inr (.build session (some (if bit then right else left))))):=rfl
    simpa only [challenge,StateT.run,ite_eq_left admitted,bind_pure_comp,isQueryBoundP_map_iff,sameClass] using bounded
  · simp only [challenge,StateT.run,ite_eq_right admitted,isQueryBoundP_pure]

/-- Public query-by-query resource accounting includes every challenge refusal and retains all fourteen native coordinates. -/
theorem query_bound (kind :Fin 14) (bit :Bool) (query :Spec.Domain) (before :Monitor):
    ((handler bit query).run before).IsQueryBoundP
      (fun native=>RegistrationNativeInterface.queryClass native=kind)
      (if RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass query=kind then 1 else 0):=by
  cases query with
  | inl query=>exact ordinary_bound kind query before
  | inr query=>cases query with
    | build session left right=>exact challenge_bound kind bit session left right before

/-- The complete adaptive compiler respects the original public budget, including all failed attempts, with no added source coin draw. -/
theorem compile_bound {A :Type} (budget :PqxdhDeploymentInterface.Budget) (bit :Bool)
    (work :OracleComp Spec A) (bounded :RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before :Monitor):RegistrationNativeInterface.Respects budget (compile bit work before):=by
  intro kind
  exact OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step (bounded kind)
    (fun query current=>query_bound kind bit query current) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound
