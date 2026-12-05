-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordServerAgreement
/-! The actual Current typed Accept runs on the live opaque carrier with the original pin, authentication, replay, reservation, bounded agreement and one-use retention branches. Returned observations retain the fixed view-interface order: reply followed by observations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open PqxdhKemIndCca
section Accept
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- Actual pin/view/counter and stateful authentication/reservation leaves retain the same source state boundaries. -/
noncomputable def serverSideH :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (OM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .view => liftObservedH do
      let before ← getNativeH
      pure (⟨before.server.control, before.server.consumed⟩ :
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)
  | .tick => liftObservedH do
      let before ← getNativeH
      putNativeH { before with parsedAccepts := before.parsedAccepts + 1 }
  | .pin => liftObservedH do
      let before ← getNativeH
      pure (.ok (.Some before.server.pin))
  | .authenticate pin packet => liftObservedH
      (authenticateH setup.source.crypto source.verify pin packet)
  | .reserve => liftObservedH (platformWorkH reserveRegistration)

/-- Root-reference Current dispatch uses the actual driver, replay-aware store and side leaves. -/
noncomputable def acceptHandlerH (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (OM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl (.inl query) => serverDriverH setup checks representation seed selected pairs publicKey challenge exposed rootIndex query
  | .inl (.inr ready) => liftObservedH (retainReferenceH ready)
  | .inr query => serverSideH setup reserveRegistration query

/-- The original typed Accept AST retains all source refusal, failure, divergence and completed outcomes. -/
noncomputable def acceptObservedH (rootIndex : Nat) (packet : registration.InitPacket) :
    OM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Nat)) :=
  simulateQ (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- One actual typed Accept returns the original SDK reply and its complete per-call root observations. -/
noncomputable def acceptH (rootIndex : Nat) (packet : registration.InitPacket) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option Nat) × List (Option Handle)) :=
  runObservedH (acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex packet)

end Accept
#guard_full_output_values acceptH includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, serverDriverH,
  retainReferenceH, authenticateH, runObservedH]
#guard_full_output_values serverSideH includes [platformWorkH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptH
