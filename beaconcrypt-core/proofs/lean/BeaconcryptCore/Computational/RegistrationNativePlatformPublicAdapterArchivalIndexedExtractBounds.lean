-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract
/-! The concrete whole correlated Extract adversary bills its actual entire KEM preparation sampler, exact source root allowance, hidden candidate and random family replies. The operational native callback coin certificate remains separately scoped. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativePlatformPublicAdapterArchivalIndexedExtract (prepare client Prepared)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The actual full preparation samples C+1 generated pairs and one genuine encapsulation, with the supplied individual primitive sampler bills and no selected-key support shortcut. -/
theorem prepare_uniform (setup : Setup base KemSK) (count : Nat) (selected : Fin (count + 1)) (qKeygen qEncap : Nat)
    (keygen : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encap : ∀ publicKey, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap) :
    (prepare setup count selected).IsTotalQueryBound (qKeygen + qKeygen * count + qEncap) := by
  unfold prepare
  rw [Nat.add_assoc]
  apply isTotalQueryBound_bind keygen
  intro chosen
  apply isTotalQueryBound_bind (PqxdhLiveKemSelection.family_uniform _ qKeygen count keygen)
  intro others
  simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using encap chosen.1


section Client
variable (setup : Setup base KemSK) (checks : Checks)
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (RegistrationNativeKemServerState.State n source × P) ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (past : Archive)

/-- Full actual KEM preparation introduces no hidden-root family call; the complete indexed client derives all family queries from its actual first-phase source allowance. -/
theorem client_family (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (cap : Nat)
    (bounded : (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsTotalQueryBound cap) :
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_family (prepare setup budget.create selected))
  intro prepared _
  exact RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.client_family setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val
    (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public) cap bounded

/-- The concrete adversary explicitly includes the whole KEM sampler in its local coin bill; a separate actual native callback bill composes by addition. -/
theorem client_coins (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (qKeygen qEncap qNative : Nat)
    (keygen : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encap : ∀ publicKey, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap)
    (native : ∀ prepared : Prepared KemSK,
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val
        (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)).IsQueryBoundP
          PqxdhCorrelatedExtractQueryBounds.IsCoin qNative) :
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin (qKeygen + qKeygen * budget.create + qEncap + qNative) := by
  unfold client
  exact isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_uniform _ _
    (prepare_uniform setup budget.create selected qKeygen qEncap keygen encap)) (fun prepared _ => native prepared)

/-- The complete actual KEM-preparing reduction retains candidate32 and random64-per-root challenger bills and exact128/64-byte family operand charges. The supplied operational native coin certificate remains a resource obligation. -/
theorem experiment_bills (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (qCoins cap : Nat)
    (coins : (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins)
    (bounded : (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsTotalQueryBound cap) :
    (PqxdhCorrelatedExtractFamily.realGame setup.hmac
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)).IsTotalQueryBound (qCoins + 64 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) (128 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) (64 * cap) := by
  have calls := client_family setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected cap bounded
  exact ⟨PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound setup.hmac _ qCoins coins,
    PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins cap coins calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ cap calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ cap calls⟩
end Client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.prepare_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.prepare_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.client_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.client_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.client_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.client_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.experiment_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds
