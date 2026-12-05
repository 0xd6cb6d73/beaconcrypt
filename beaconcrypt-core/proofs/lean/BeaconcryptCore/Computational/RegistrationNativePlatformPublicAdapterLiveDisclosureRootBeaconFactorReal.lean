-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedFactor
/-! Erasing only explicit private root calls preserves the exact existing Beacon factor with its complete first-record Stage tape. Both nested environment state and every actual record outcome remain in the source comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal
open BeaconcryptCore.Refinement
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary A Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)

/-- The Env-only reification of an unchanged primitive program retains every original old-interface leaf and mutable environment after root erasure. -/
theorem old_lower (work : RegistrationNativeBeaconPhaseCommutation.Lower n KemSK Auxiliary A)
    (environment : EnvState Auxiliary) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.oldLower (n := n) (source := source) (E := E) work).run environment) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted (work.run environment)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _

/-- The complete root-aware agreement leaf keeps its literal reply and whole current environment alongside the exact ordinary source tree. -/
theorem agreement (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationAgreementExecutor.Request) (environment : EnvState Auxiliary) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query).run environment) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativeBeaconPhaseCommutation.agreement (Auxiliary := Auxiliary) setup owner oneTime query).run environment)) := by
  have actual := congrFun (congrFun
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement_real (n := n) (E := E) setup owner oneTime query)
      ([] : RegistrationNativeBeaconFrontend.State source)) environment
  change simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime query).run []).run environment) =
    simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (simulateQ RegistrationNativeKemBeaconCompiler.trusted
        (((RegistrationNativeBeaconFrontend.agreement setup owner oneTime query).run []).run environment)) at actual
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_lift,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_run,
    RegistrationNativeBeaconPhaseCommutation.agreement_lift, RegistrationNativeBeaconPhaseCommutation.lift_run] at actual
  simp only [simulateQ_map] at actual
  have projected := congrArg (Functor.map (fun value => (value.1.1, value.2))) actual
  simp only [Functor.map_map, Prod.eta] at projected
  exact (id_map _).symm.trans (projected.trans (id_map _))

/-- Root erasure retains an arbitrary complete unchanged primitive program and every mutable environment field. -/
theorem old_program {J : Type} {queries : OracleSpec J}
    (implementation : QueryImpl queries (RegistrationNativeBeaconPhaseCommutation.Lower n KemSK Auxiliary))
    (work : OracleComp queries A) (environment : EnvState Auxiliary) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((simulateQ (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.oldLower
        (n := n) (source := source) (E := E) (implementation query)) work).run environment) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted ((simulateQ implementation work).run environment)) := by
  have handlers : (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup).mapStateTBase
      (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.oldLower
        (n := n) (source := source) (E := E) (implementation query)) =
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old.mapStateTBase
        (RegistrationNativeKemBeaconCompiler.trusted.mapStateTBase implementation) := by
    funext selected current
    exact old_lower setup (implementation selected) current
  rw [QueryImpl.simulateQ_mapStateTBase_run (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup),
    QueryImpl.simulateQ_mapStateTBase_run RegistrationNativeKemBeaconCompiler.trusted,
    QueryImpl.simulateQ_mapStateTBase_run RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, handlers]

/-- The entire root-aware agreement keeps every intermediate phase result and current environment in the exact source tree. -/
theorem agreement_program (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationAgreementExecutor.Spec A) (environment : EnvState Auxiliary) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work).run environment) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((simulateQ (RegistrationNativeBeaconPhaseCommutation.agreement (Auxiliary := Auxiliary) setup owner oneTime) work).run environment)) := by
  have handlers : (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup).mapStateTBase
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) =
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old.mapStateTBase
        (RegistrationNativeKemBeaconCompiler.trusted.mapStateTBase (RegistrationNativeBeaconPhaseCommutation.agreement (Auxiliary := Auxiliary) setup owner oneTime)) := by
    funext selected current
    exact agreement setup owner oneTime selected current
  rw [QueryImpl.simulateQ_mapStateTBase_run (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup),
    QueryImpl.simulateQ_mapStateTBase_run RegistrationNativeKemBeaconCompiler.trusted,
    QueryImpl.simulateQ_mapStateTBase_run RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, handlers]

/-- The actual reached first-record Stage, full optional record reply and complete mutable environment survive root erasure jointly. -/
theorem first (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (initial : registration.BeaconInitialKdf) (before : EnvState Auxiliary × List Log) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord (n := n) (mlSource := source) (E := E) setup wire note initial).run before) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.firstRecord (n := n) setup wire note initial).run before)) := by
  have actual := old_program (n := n) (source := source) (E := E) setup (RegistrationNativeBeaconPhaseCommutation.record setup wire)
    (RegistrationBeaconRecordExecutor.fromInitial initial) before.1
  have mapped := congrArg (Functor.map (fun result => (result.1, (result.2, before.2 ++ [note (.beaconFirstRecord initial result.1)])))) actual
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord,
    RegistrationNativePlatformPublicAdapterFinishLoggedFactor.firstRecord, StateT.run, bind_pure_comp, simulateQ_map]
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record
  exact mapped

/-- The reached agreement-to-first-record continuation retains its exact Stage tape on success, refusal, source failure and divergence. -/
theorem after_agreement (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (result : RustM agreement.AgreementEffect) (before : EnvState Auxiliary × List Log) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement (n := n) (mlSource := source) (E := E) setup wire note result).run before) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAgreement (n := n) setup wire note result).run before)) := by
  cases result with
  | fail error | div => rfl
  | ok effect => cases effect with
    | BeaconComplete agreed =>
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement
        RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAgreement
      dsimp only
      cases started : registration.begin_beacon_completion agreed with
      | fail error | div => simp only [StateT.run_pure, simulateQ_pure]
      | ok initial =>
        have actual := congrArg (Functor.map (Prod.map RegistrationNativeFinishFactor.collapse id))
          (first (n := n) (source := source) (E := E) setup wire note initial before)
        simpa only [StateT.run_map, simulateQ_map, Prod.map_def, id_eq] using actual
    | _ => rfl

/-- Actual agreement and its first record share the same original root result and literal Stage descriptor across the whole current source factor. -/
theorem accepted (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (before : EnvState Auxiliary × List Log) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted (n := n) (E := E) setup wire note owner oneTime authenticated).run before) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.accepted (n := n) setup wire note owner oneTime authenticated).run before)) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted
    RegistrationNativePlatformPublicAdapterFinishLoggedFactor.accepted
  simp only [StateT.monad_bind_def, StateT.bind, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift,
    RegistrationNativePlatformPublicAdapterFinishLoggedFactor.lift, StateT.run,
    simulateQ_bind, bind_map_left]
  have agreedLaw := agreement_program (n := n) (E := E) setup owner oneTime
    (RegistrationAgreementExecutor.beacon authenticated) before.1
  simp only [StateT.run] at agreedLaw
  rw [agreedLaw]
  apply bind_congr
  rintro ⟨agreed, environment⟩
  exact after_agreement (n := n) (source := source) (E := E) setup wire note agreed (environment, before.2)

/-- Authentication refusal and successful agreement continuation retain the exact source Stage history and complete mutable environment. -/
theorem authentication (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (before : EnvState Auxiliary × List Log) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication (n := n) (E := E) setup wire note owner oneTime reply).run before) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAuthentication (n := n) setup wire note owner oneTime reply).run before)) := by
  cases reply with
  | fail error | div => rfl
  | ok result => cases result with
    | Err control => cases control <;> rfl
    | Ok authenticated =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication,
          RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAuthentication, StateT.run_map, simulateQ_map]
        rw [accepted setup wire note owner oneTime authenticated before]

/-- The complete root-aware observed raw Finish body has the literal existing source Stage tree, including every authentication/root/record outcome and all environment journals. -/
theorem body (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (before : EnvState Auxiliary × List Log) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body (n := n) (E := E) setup wire note pending packet owner oneTime).run before) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire note pending packet owner oneTime).run before)) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
    RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body
  simp only [StateT.monad_bind_def, StateT.bind, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift,
    RegistrationNativePlatformPublicAdapterFinishLoggedFactor.lift, StateT.run, simulateQ_bind, bind_map_left]
  have authenticatedLaw := old_program (n := n) (source := source) (E := E) setup
    (RegistrationNativeBeaconPhaseCommutation.authentication (source := source) setup)
    (RegistrationResponseExecutor.begin pending packet) before.1
  simp only [StateT.run] at authenticatedLaw
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication
  rw [authenticatedLaw]
  apply bind_congr
  rintro ⟨reply, environment⟩
  exact authentication setup wire note owner oneTime reply (environment, before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.old_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.old_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.old_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.old_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.agreement_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.after_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.after_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.body
