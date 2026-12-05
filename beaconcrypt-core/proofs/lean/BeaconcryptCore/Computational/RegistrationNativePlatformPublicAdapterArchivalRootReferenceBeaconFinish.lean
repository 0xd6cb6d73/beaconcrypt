-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation
/-! A complete Finish client delegates the actual pre-agreement source prefix and then executes the reference-only agreement/first-record interface. Roots and whole Native states never enter this executable client. Its private source service preserves all original lookup, authentication, request, opening and installation effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}
abbrev ClientSpec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec
abbrev AgreementRequest := Owner mlSource × PqxdhJointGapDh.ScalarBytes × ClientSpec.Domain
def AgreementSpec : OracleSpec (AgreementRequest (mlSource := mlSource)) := fun query => ClientSpec.Range query.2.2
abbrev Spec := (Unit →ₒ Prepared mlSource) + AgreementSpec (mlSource := mlSource)
abbrev WordM := RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM
  (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)

def agreementLift (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl ClientSpec (OracleComp (Spec (mlSource := mlSource))) :=
  fun query => (Spec.query (.inr (owner, oneTime, query)) : OracleComp (Spec (mlSource := mlSource)) _)

def client : OracleComp (Spec (mlSource := mlSource)) (RustM (Option Pqxdh.Bytes)) := do
  let prepared ← (liftM ((Spec (mlSource := mlSource)).query (.inl ())) : OracleComp (Spec (mlSource := mlSource)) (Prepared mlSource))
  match prepared with
  | .finished result => pure result
  | .authenticated owner oneTime authenticated =>
      simulateQ (agreementLift owner oneTime) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)

noncomputable def source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (Spec (mlSource := mlSource))
      (StateT Roots (WordM (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)))
  | .inl () => fun roots => (fun prepared => (prepared, roots)) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare setup index packet
  | .inr (owner, oneTime, query) =>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source setup wire index owner oneTime query

/-- The owner-indexed agreement delegation uses the identical source callback and private state for every possible typed query and reply. -/
theorem agreement_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp ClientSpec Value) :
    simulateQ (source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index packet)
      (simulateQ (agreementLift owner oneTime) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source setup wire index owner oneTime) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, agreementLift, simulateQ_spec_query, source]

/-- The root-free complete Finish client is exactly the literal original candidate-free source Finish after forgetting only its private root table. All owner phases, authentication failures and record failures are covered. -/
theorem client_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (roots : Roots) :
    Prod.fst <$> (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (Auxiliary := Auxiliary) setup wire index packet)
      client).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare_source]
  unfold client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, source]
  change Prod.fst <$> ((fun prepared => (prepared, roots)) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare
        (n := n) (mlSource := mlSource) (E := E) (Auxiliary := Auxiliary) setup index packet >>= fun result =>
      (simulateQ (source setup wire index packet) (match result.1 with
        | .finished reply => pure reply
        | .authenticated owner oneTime authenticated =>
            simulateQ (agreementLift owner oneTime) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run result.2) = _
  simp only [map_bind, bind_map_left]
  apply bind_congr
  intro prepared
  cases prepared with
  | finished result => rfl
  | authenticated owner oneTime authenticated =>
    rw [agreement_source, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.client]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreement_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreement_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source
