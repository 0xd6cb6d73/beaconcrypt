-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore
/-! Actual preparation executes pin, occupancy, owned transcript hashing and reservation. It cannot issue the admitted material service query; the service descriptor is merely returned for the later exact resumption. Every source refusal and malformed reply is included in the zero-service bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources
open RegistrationNativePlatformServerFrontendProgram (Spec)
open RegistrationServerMaterialFrontend (State token)
open RegistrationServerReferenceRoot (Ready)

def serviceQuery : RegistrationNativePlatformServerFrontendProgram.Request → Prop
  | .service _ _ _ => True
  | _ => False

instance : DecidablePred serviceQuery
  | .adHash _ => isFalse id
  | .pin _ => isFalse id
  | .reserve => isFalse id
  | .present _ => isFalse id
  | .service _ _ _ => isTrue trivial

/-- The reservation leaf never evaluates a material service. -/
theorem afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message action before).IsQueryBoundP serviceQuery 0 := by
  cases action with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok initial =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult,
        RegistrationNativePlatformServerFrontendProgram.reserve, isQueryBoundP_query_bind_iff]
      constructor
      · exact Or.inl (by simp only [serviceQuery, not_false_eq_true])
      · intro admitted
        cases admitted <;> exact isQueryBoundP_pure _ _ _

/-- Occupancy and completion run no service on either admission or rejection. -/
theorem afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (occupied : Bool) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message occupied before).IsQueryBoundP serviceQuery 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy
  cases lookup.resume occupied with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok pending =>
      simp only [RegistrationNativePlatformServerFrontendProgram.adHash, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl id, fun hashed => afterResult control message
        (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$> hashed) before⟩

/-- Every literal pin/lookup/size branch has zero material-service calls before returning its descriptor. -/
theorem afterPin (control : pqxdh.ServerState) (ready : Ready) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready application current before).IsQueryBoundP serviceQuery 0 := by
  cases current with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok answer => cases answer with
    | none => exact isQueryBoundP_pure _ _ _
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin
      dsimp! only
      cases peer.begin_completion_lookup control pin (token ready) application with
      | fail error => exact isQueryBoundP_pure _ _ _
      | div => exact isQueryBoundP_pure _ _ _
      | ok answer => cases answer with
        | Err previous => exact isQueryBoundP_pure _ _ _
        | Ok lookup =>
          simp only
          cases lookup.request with
          | fail error => exact isQueryBoundP_pure _ _ _
          | div => exact isQueryBoundP_pure _ _ _
          | ok keyId =>
            by_cases fits : RegistrationServerSdkSource.preflight application keyId = true
            · simp only [ite_eq_left fits, RegistrationNativePlatformServerFrontendProgram.present,
                isQueryBoundP_query_bind_iff]
              constructor
              · exact Or.inl (by simp only [serviceQuery, not_false_eq_true])
              · intro occupied
                exact afterOccupancy control lookup ready.reference occupied before
            · simp only [ite_eq_right fits]
              exact isQueryBoundP_pure _ _ _

/-- The repeated pin callback also leaves the zero-service budget unchanged. -/
theorem complete (ready : Ready) (application : Slice U8) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready application before).IsQueryBoundP serviceQuery 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete,
    RegistrationNativePlatformServerFrontendProgram.pin, isQueryBoundP_query_bind_iff]
  constructor
  · exact Or.inl (by simp only [serviceQuery, not_false_eq_true])
  · intro current
    exact afterPin before.control ready application current before

/-- The entire literal one-use preparation issues no material service, including missing handles and normalized conversion cancellation. -/
theorem prepare (handle : Nat) (application : Option (Slice U8)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle application before).IsQueryBoundP serviceQuery 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare
  cases RegistrationServerMaterialFrontend.take handle before with
  | mk selected current => cases selected with
    | none => exact isQueryBoundP_pure _ _ _
    | some ready => cases application with
      | none => exact isQueryBoundP_pure _ _ _
      | some application => exact complete ready application current


/-- Only the actual pending transcript-hash leaf is counted. -/
def adHashQuery : RegistrationNativePlatformServerFrontendProgram.Request → Prop
  | .adHash _ => True
  | _ => False

instance : DecidablePred adHashQuery
  | .adHash _ => isTrue trivial
  | .pin _ => isFalse id
  | .reserve => isFalse id
  | .present _ => isFalse id
  | .service _ _ _ => isFalse id

/-- Reservation cannot request transcript AD hashing. -/
theorem adHash_afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message action before).IsQueryBoundP adHashQuery 0 := by
  cases action with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok initial =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult,
        RegistrationNativePlatformServerFrontendProgram.reserve, isQueryBoundP_query_bind_iff]
      constructor
      · exact Or.inl (by simp only [adHashQuery, not_false_eq_true])
      · intro admitted
        cases admitted <;> exact isQueryBoundP_pure _ _ _

/-- Occupancy reaches at most one actual owned AD-hash request; its reservation continuation has none. -/
theorem adHash_afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (occupied : Bool) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message occupied before).IsQueryBoundP adHashQuery 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy
  cases lookup.resume occupied with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok pending =>
      simp only [RegistrationNativePlatformServerFrontendProgram.adHash, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (by decide), fun hashed => adHash_afterResult control message
        (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$> hashed) before⟩

/-- All pin, lookup and preflight outcomes retain the one-AD-hash allowance. -/
theorem adHash_afterPin (control : pqxdh.ServerState) (ready : Ready) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready application current before).IsQueryBoundP adHashQuery 1 := by
  cases current with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok answer => cases answer with
    | none => exact isQueryBoundP_pure _ _ _
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin
      dsimp! only
      cases peer.begin_completion_lookup control pin (token ready) application with
      | fail error => exact isQueryBoundP_pure _ _ _
      | div => exact isQueryBoundP_pure _ _ _
      | ok answer => cases answer with
        | Err previous => exact isQueryBoundP_pure _ _ _
        | Ok lookup =>
          simp only
          cases lookup.request with
          | fail error => exact isQueryBoundP_pure _ _ _
          | div => exact isQueryBoundP_pure _ _ _
          | ok keyId =>
            by_cases fits : RegistrationServerSdkSource.preflight application keyId = true
            · simp only [ite_eq_left fits, RegistrationNativePlatformServerFrontendProgram.present,
                isQueryBoundP_query_bind_iff]
              constructor
              · exact Or.inl (by simp only [adHashQuery, not_false_eq_true])
              · intro occupied
                exact adHash_afterOccupancy control lookup ready.reference occupied before
            · simp only [ite_eq_right fits]
              exact isQueryBoundP_pure _ _ _

/-- The literal completion pin request adds no AD hash of its own. -/
theorem adHash_complete (ready : Ready) (application : Slice U8) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready application before).IsQueryBoundP adHashQuery 1 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete,
    RegistrationNativePlatformServerFrontendProgram.pin, isQueryBoundP_query_bind_iff]
  constructor
  · exact Or.inl (by simp only [adHashQuery, not_false_eq_true])
  · intro current
    exact adHash_afterPin before.control ready application current before

/-- Literal one-use preparation reaches at most one owned AD-hash request, including every refusal. -/
theorem adHash_prepare (handle : Nat) (application : Option (Slice U8)) (before : State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle application before).IsQueryBoundP adHashQuery 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare
  cases RegistrationServerMaterialFrontend.take handle before with
  | mk selected current => cases selected with
    | none => exact isQueryBoundP_pure _ _ _
    | some ready => cases application with
      | none => exact isQueryBoundP_pure _ _ _
      | some application => exact adHash_complete ready application current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.serviceQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.serviceQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.instDecidablePredRequestServiceQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.instDecidablePredRequestServiceQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterOccupancy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.afterPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHashQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHashQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.instDecidablePredRequestAdHashQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.instDecidablePredRequestAdHashQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterOccupancy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_afterPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.adHash_prepare
