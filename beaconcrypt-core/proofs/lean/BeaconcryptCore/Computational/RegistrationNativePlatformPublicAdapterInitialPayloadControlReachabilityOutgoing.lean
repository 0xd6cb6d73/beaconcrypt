-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard



variable {n : Nat} {Auxiliary A B : Type}
open RegistrationNativeBeaconFrontend (M)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublication (callbacks)

private theorem run_bind (work : M n Unit source Auxiliary A) (next : A → M n Unit source Auxiliary B)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((work >>= next).run owners).run env) = (do
      let result ← (work.run owners).run env
      ((next result.1.1).run result.1.2).run result.2) := rfl

/-- Erasing only the local owner/environment output recovers the concrete public hash and Ed-signing callbacks; actual callback probability trees remain intact. -/
theorem query_output (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (fun result => result.1.1) <$>
      (((RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner query).run owners).run env) =
        callbacks owner.identitySeed query := by
  classical
  cases query with
  | inl request => cases request with
    | hash request =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, RegistrationNativeBeaconFrontend.hash,
        RegistrationNativeBeaconFrontend.effect, callbacks, StateT.run_lift, StateT.run_map,
        bind_pure_comp, Functor.map_map]
      rfl
    | sign request payload digest =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, callbacks, StateT.run_pure, map_pure]
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing, callbacks]
    split_ifs <;> simp only [RegistrationNativeBeaconFrontend.logEd, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, pure_bind, map_pure]

/-- The complete outgoing source tree has the same actual crypto/publication result under these explicit callbacks, with no assumption about a whole method or final run. -/
theorem program_output (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (work : OracleComp RegistrationBeaconInitExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (fun result => result.1.1) <$>
      (((simulateQ (RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner) work).run owners).run env) =
        simulateQ (callbacks owner.identitySeed) work := by
  induction work using OracleComp.inductionOn generalizing owners env with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, run_bind, map_bind]
    have branch : (fun (result : (RegistrationBeaconInitExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary) => (fun final => final.1.1) <$>
        (((simulateQ (RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner) (next result.1.1)).run result.1.2).run result.2)) =
        (fun (result : (RegistrationBeaconInitExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary) => simulateQ (callbacks owner.identitySeed) (next result.1.1)) := by
      funext result
      exact ih _ _ _
    rw [branch]
    simpa only [bind_map_left] using congrArg
      (fun step => step >>= fun answer => simulateQ (callbacks owner.identitySeed) (next answer))
      (query_output index owner query owners env)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing.query_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing.query_output
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing.program_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing.program_output
