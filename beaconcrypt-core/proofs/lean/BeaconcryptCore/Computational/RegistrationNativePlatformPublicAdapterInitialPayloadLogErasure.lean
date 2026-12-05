-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution
/-! Erasing only the original source-operation log preserves the entire adaptive initial-payload challenge observation and frozen receipt, including source failure and divergence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Spec Admissible project)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private dispatch record recordOrdinary)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


abbrev Log := RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev Logged := (P×Log (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))×Private R
abbrev Plain := P×Private R
abbrev Outcome (P A :Type) := RustM (A×RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)×(RegistrationNativePlatformSdkReification.Backend n KemSK×P)

def eraseStore (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Plain (P:=P) (R:=R)) :=
  {before with backend:=(before.backend.1,before.backend.2.1.1,before.backend.2.2)}

def eraseOutcome (output :Outcome (n:=n) (KemSK:=KemSK) (R:=R) (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P)) A) :
    Outcome (n:=n) (KemSK:=KemSK) (R:=R) (Plain (P:=P) (R:=R)) A :=
  (output.1,output.2.1,output.2.2.1.1,output.2.2.2)

/-- Application observation and actual poststate survive erasure of the middle private source-log component. -/
theorem ordinary_source (query :OrdinarySpec.Domain)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))) :
    eraseOutcome <$>run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) query) before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) query) (eraseStore before) :=by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe,Functor.map_map]
  have original:=RegistrationNativePlatformPublicAdapterLoggedDispatcher.query_erase configuration created (.inl query)
    (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)
  have stored:RegistrationNativePlatformPublicAdapterSourceEvents.store (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)=
      RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (eraseStore before):=rfl
  rw [stored] at original
  rw [←original,Functor.map_map]
  congr 1
  funext result
  rcases result with ⟨reply,backend⟩
  cases reply <;>rfl

/-- Erasing the source log retains the exact selected Build and its pre-execution witness on success, refusal, failure and divergence. -/
theorem challenge_source (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))) :
    eraseOutcome <$>run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit session left right) before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit session left right) (eraseStore before) :=by
  by_cases admitted:!before.backend.2.2.selected.isSome ∧Admissible left right
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted _ _ _ _ _ before admitted,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted _ _ _ _ _ (eraseStore before) admitted,
      Functor.map_map]
    have original:=RegistrationNativePlatformPublicAdapterLoggedDispatcher.query_erase configuration created
      (.inl (.inr (.build session (some (if bit then right else left)))))
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)
    have stored:RegistrationNativePlatformPublicAdapterSourceEvents.store (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)=
      RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (eraseStore before):=rfl
    rw [stored] at original
    rw [←original,Functor.map_map]
    congr 1
    funext result
    rcases result with ⟨reply,backend⟩
    cases reply <;>rfl
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused _ _ _ _ _ before admitted,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused _ _ _ _ _ (eraseStore before) admitted,map_pure]
    rfl

/-- Every public query of this named extension commutes with erasing only the private source-operation log. -/
theorem query (bit :Bool) (selected :Spec.Domain)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))) :
    eraseOutcome <$>run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit selected) before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit selected) (eraseStore before) :=by
  cases selected with
  | inl selected=>exact ordinary_source configuration created selected before
  | inr selected=>cases selected with
    | build session left right=>exact challenge_source configuration created bit session left right before

/-- Log erasure preserves the whole adaptive challenge program and all literal source stopping outcomes. -/
theorem program (bit :Bool) (work :OracleComp Spec A)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Logged (n:=n) (KemSK:=KemSK) (R:=R) (P:=P))) :
    eraseOutcome <$>run (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work) before=
      run (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit) work) (eraseStore before) :=by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value=>
    simp only [simulateQ_pure,RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure,map_pure]
    rfl
  | query_bind selected next ih=>
    rw [simulateQ_bind,simulateQ_bind,simulateQ_spec_query,simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,map_bind]
    rw [←query configuration created bit selected before,bind_map_left]
    apply bind_congr
    rintro ⟨reply,after⟩
    cases reply with
    | fail error|div=>rfl
    | ok pair=>exact ih pair.1 (RegistrationNativePlatformPublicAdapterSourceRuntime.join pair.2 after)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.ordinary_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.challenge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.program
