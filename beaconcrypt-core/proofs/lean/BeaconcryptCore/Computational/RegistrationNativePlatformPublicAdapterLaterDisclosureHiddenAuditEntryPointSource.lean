-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntrySampler

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! This internal compiler names the original memo miss by explicit Message bytes. Its uniform interpretation is the literal original World-external program, including every other effect. The outer memo continues to suppress repeated points and retain full overflow answers. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P A : Type}

/-- The compiler keeps original World effects separate from the named complete entry draw. -/
abbrev EntryPointSpec (n : Nat) := EnvEffects n + (Pqxdh.Bytes →ₒ PqxdhServerAuthKeySchedule.Output)

/-- Every original effect is forwarded with its original reply type and continuation. -/
noncomputable def entryPointEnv : QueryImpl (EnvEffects n) (OracleComp (EntryPointSpec n)) :=
  fun query => OracleComp.lift ((EntryPointSpec n).query (.inl query))

/-- The original miss semantics: a named point draws one full uniform Output; all original effects are literal. -/
noncomputable def entryPointUniform : QueryImpl (EntryPointSpec n)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)
  | .inl query => OracleComp.lift ((EnvEffects n).query query)
  | .inr _ => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      ($ᵗ PqxdhServerAuthKeySchedule.Output)

/-- The actual receive control flow with only its original cache-miss draw given an explicit Message coordinate. -/
noncomputable def entryReceivePoint
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n))) := fun query before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
    match lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output => pure (true, remember
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)
    | none => (fun output => (true, remember
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)) <$>
        OracleComp.lift ((EntryPointSpec n).query
          (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList))
  else pure (false, before)

/-- Naming the miss leaves the actual complete original receive program unchanged under uniform interpretation. -/
theorem entry_receive_point_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((entryReceivePoint source hmac query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before := by
  simp only [entryReceivePoint, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run]
  split
  · cases cached : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output => simp only [simulateQ_pure]
    | none => simp only [simulateQ_map, simulateQ_spec_query, entryPointUniform]
  · rfl

/-- Forwarding then uniformly interpreting arbitrary original effects is exactly their unchanged free program. -/
theorem entry_point_env_source (work : OracleComp (EnvEffects n) A) :
    simulateQ entryPointUniform (simulateQ entryPointEnv work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryPointEnv, entryPointUniform]
    exact bind_congr ih

/-- The compiler forwards an entire existing stateful effect program, retaining the exact complete returned state. -/
noncomputable def entryPointLift {S : Type} (work : StateT S
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A) :
    StateT S (OracleComp (EntryPointSpec n)) A := fun before => simulateQ entryPointEnv (work.run before)

/-- The actual old/presence driver split, with original old callbacks and explicit point queries only at real receive misses. -/
noncomputable def entryPointDriver
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)))
  | .inl selected => entryReceivePoint source hmac selected
  | .inr query => entryPointLift (old query)

private theorem point_run_source {ι S Value : Type} {spec : OracleSpec ι}
    (compiled : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (original : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (head : ∀ query before, simulateQ entryPointUniform ((compiled query).run before) = (original query).run before)
    (work : OracleComp spec Value) (before : S) :
    simulateQ entryPointUniform ((simulateQ compiled work).run before) = (simulateQ original work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [head query before]
    exact bind_congr fun result => ih result.1 result.2

/-- The complete original adaptive driver has the same literal free program after naming and uniformly interpreting its miss draws. -/
theorem entry_point_driver_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((simulateQ (entryPointDriver source hmac old) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac old) work).run before := by
  apply point_run_source
  intro query current
  rcases query with selected | query
  · exact entry_receive_point_source source hmac selected current
  · exact entry_point_env_source ((old query).run current)

section Finish
variable {ι : Type} {base : OracleSpec ι}
variable (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
  QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (index : Nat) (packet : Option registration.ResponsePacket)

/-- The actual Finish handler retains its complete original prefix and post branches, naming only receive misses inside its original agreement driver. -/
noncomputable def entryPointFinishHandler :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)))
  | .inl () => entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
      hide hmac old setup wire index packet (.inl ()))
  | .inr (owner, oneTime, .inl query) => entryPointDriver setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (old owner oneTime)) query
  | .inr (owner, oneTime, .inr ready) => entryPointLift
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        hide hmac old setup wire index packet (.inr (owner, oneTime, .inr ready)))

/-- The original root-reference Finish client over the point-naming compiler. No branch or callback is replaced by a simplified controller. -/
noncomputable def entryPointFinish :
    StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (entryPointFinishHandler hide hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- Uniform interpretation of the named misses gives the complete literal original Finish callback, with all original replies and reached state. -/
theorem entry_point_finish_source (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((entryPointFinish hide hmac old setup wire index packet).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac old setup wire index packet).run before := by
  apply point_run_source
  intro query current
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · exact entry_point_env_source _
  · rcases query with selected | query
    · exact entry_receive_point_source setup.source hmac selected current
    · exact entry_point_env_source _
  · exact entry_point_env_source _

end Finish

section Accept
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
  (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
variable (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)

/-- The actual Current Accept handler forwards retention, side effects and old driver queries literally; only receive misses become explicit point queries. -/
noncomputable def entryPointAcceptHandler :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)))
  | .inl (.inl query) => entryPointDriver source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old) query
  | .inl (.inr ready) => entryPointLift
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserveRegistration (.inl (.inr ready)))
  | .inr query => entryPointLift
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserveRegistration (.inr query))

/-- The original typed Accept controller, including all authentication, replay, retention and failure branches, over the point-naming compiler. -/
noncomputable def entryPointAccept (packet : registration.InitPacket) :
    StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) (RustM (Option Nat)) :=
  simulateQ (entryPointAcceptHandler source hmac old crypto verify reserveRegistration)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- Uniform interpretation gives the exact complete original Accept callback and its entire reached entry state. -/
theorem entry_point_accept_source (packet : registration.InitPacket) (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((entryPointAccept source hmac old crypto verify reserveRegistration packet).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac old crypto verify
        reserveRegistration packet).run before := by
  apply point_run_source
  intro query current
  rcases query with (query | ready) | query
  · rcases query with selected | query
    · exact entry_receive_point_source source hmac selected current
    · exact entry_point_env_source _
  · exact entry_point_env_source _
  · exact entry_point_env_source _

end Accept

/-- The private first-touch allocator and slot cache retained by the named-draw interpretation. -/
abbrev EntryPointAux (n : Nat) := RegistrationNativeG3FirstTouch.Alloc n × RegistrationNativeG3FirstTouch.Cache n

/-- The stateful named-draw interpretation forwards original effects and runs only point requests through the actual lazy first-touch service. -/
noncomputable def entryPointLazy : QueryImpl (EntryPointSpec n)
    (StateT (EntryPointAux n) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))
  | .inl query => StateT.lift (OracleComp.lift ((EnvEffects n).query query))
  | .inr point => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
      (RegistrationNativeG3FirstTouch.lazySlots (.inr point))

/-- The stateful point interpreter has the actual full-output fresh-miss law and retains the complete post-allocator, including overflow. -/
theorem entry_point_lazy_fresh (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (absent : point ∉ points)
    (cache : RegistrationNativeG3FirstTouch.Cache n)
    (free : ∀ slot : Slot n, points.length ≤ slot.val → cache slot = none) :
    Prod.map id Prod.fst <$>
        (entryPointLazy (.inr point)).run (pointAlloc (n := n) points, cache) =
      (fun output => (output, pointAlloc (n := n) (points ++ [point]))) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
          ($ᵗ PqxdhServerAuthKeySchedule.Output) := by
  change Prod.map id Prod.fst <$>
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      ((RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run (pointAlloc (n := n) points, cache)) = _
  have lifted := congrArg (fun work : ProbComp (PqxdhServerAuthKeySchedule.Output × RegistrationNativeG3FirstTouch.Alloc n) =>
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work)
    (point_alloc_lazy_fresh points point absent cache free)
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, simulateQ_map] using lifted

/-- Every arbitrary original effect program preserves the whole auxiliary allocator/cache and retains its exact original effects, replies and adaptive continuation. -/
theorem entry_point_lazy_env (work : OracleComp (EnvEffects n) A) (before : EntryPointAux n) :
    (simulateQ entryPointLazy (simulateQ entryPointEnv work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryPointEnv, entryPointLazy, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
    exact bind_congr fun reply => ih reply before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointSpec

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointSpec excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointEnv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointEnv excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointUniform

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointUniform includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceivePoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceivePoint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceivePoint includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_env_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_env_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_env_source excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLift

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLift includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointEnv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointDriver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointDriver

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointDriver includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceivePoint]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinishHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinishHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointDriver]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinish

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinish includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAcceptHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAcceptHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAcceptHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointDriver]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAccept

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAccept includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointAux' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointAux

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointAux excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLazy includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouch.lazySlots]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_fresh

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_fresh includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_fresh]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_env

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_env excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]
