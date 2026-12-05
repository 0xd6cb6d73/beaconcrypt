-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps
/-! Actual Server Word Accept preserves the existing zero-private-creation source certificate through exact marker realization. A fixed realization witness is proof-only and does not assert key or output identity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "Root" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "SourceCreate" => RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) RegistrationNativeKemBeaconFootprint.Kind.create
private theorem realize_step (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : (Root).Domain) (marker : RegistrationNativeSecretWord.Word) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize candidate query).run marker).IsQueryBoundP
      (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) (if SourceCreate query then 1 else 0) := by
  rcases query with (ambient | (poolQuery | key)) | (rootRequest | publicQuery)
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate,
    RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate,
    RegistrationNativeKemCompilerFootprint.predicate,
    StateT.run, simulateQ_map, isQueryBoundP_map_iff, isQueryBoundP_query_iff, Creates]
  cases poolQuery <;> simp [simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff, Creates]
private theorem realize_program (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp Root Value) (cap : Nat) (marker : RegistrationNativeSecretWord.Word)
    (bounded : work.IsQueryBoundP SourceCreate cap) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize candidate) work).run marker).IsQueryBoundP
      (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) cap :=
  bounded.simulateQ_run_of_step
    (fun query marked state => by simpa only [marked, ite_true] using realize_step (n := n) (source := source) (E := E) (KemSK := KemSK) candidate query state)
    (fun query unmarked state => by simpa only [unmarked, ite_false] using realize_step (n := n) (source := source) (E := E) (KemSK := KemSK) candidate query state) marker

/-- Complete actual Word Accept creates no private-pool key, including all pin, authentication, replay, reservation and failure paths. -/
theorem accept_zero (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks packet).IsQueryBoundP (Creates (KemSK := KemSK)) 0 := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize
    (n := n) (source := source) (E := E) (KemSK := KemSK) candidate checks packet]
  exact (isQueryBoundP_map_iff _ Prod.fst 0).2
    (realize_program (n := n) (source := source) (E := E) (KemSK := KemSK) candidate _ 0
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.typed_zero
        (n := n) (source := source) (E := E) (KemSK := KemSK) checks .create packet))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.accept_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.accept_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.accept_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.typed_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.realize_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.realize,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify]
