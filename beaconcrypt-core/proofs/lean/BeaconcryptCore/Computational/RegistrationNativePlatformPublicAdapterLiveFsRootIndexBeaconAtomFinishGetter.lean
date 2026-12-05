-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! The actual Beacon agreement decapsulation reads the installed reserved atom in either getter phase. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

theorem agreement_decap_atom (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (ciphertext : PqxdhBeaconPhase2Preparation.Ciphertext) (marker : Word)
    (handle : owner.kemHandle = selected) (target : PqxdhPhase2InputBytes.ciphertext ciphertext = challenge)
    (environment finalEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (reply : core.option.Option Word)
    (called : ((reply, finalEnv), after) ∈ support ((simulateQ modelService
      ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime
        (.decapsulate (.Some ciphertext), marker)).run environment)).run before)) : reply = .Some .atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    StateT.run_map] at called
  rw [handle, target] at called
  simp only [Functor.map_map] at called
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have atom := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.model_reserved_decapsulate
    setup ambient selected pairs publicKey challenge candidate root exposed before pair present actual reached
  cases same
  rw [atom]
  rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.agreement_decap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.agreement_decap_atom
