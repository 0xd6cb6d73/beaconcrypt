-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceWordInvariant
/-! The same deterministic observer has the complete tagged byte client marginal. The layer derives all per-query laws and preservation internally, preserving the entire original byte Word state, tag table, pin cache and client bookkeeping. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack Layer)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG ledgerG)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

noncomputable def projectClientO (root : RootOutput) (before : ClientStateO n source P KemSK) :
    StateG RootT source KemSK ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState
        (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :=
  (mapClientG (realizeRootO cfg.setup.source root) before.1, projectWordO cfg.setup.source root before.2)

noncomputable def taggedClientB (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (root : RootOutput) :=
  stack (ledgerG lastOf cfg.setup.source.crypto serverKid bounds refused) (taggedWordB cfg index target root)

noncomputable def observerLayer (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :=
  Layer.stacked (cells cfg)
    (ledgerG lastOf cfg.setup.source.crypto serverKid bounds refused) (taggedWordB cfg index target)
    (ledgerG lastO cfg.setup.source.crypto serverKid bounds refused) (wordO cfg index target)
    (fun root => tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root))
    (fun root => mapClientG (realizeRootO cfg.setup.source root)) (projectWordO cfg.setup.source)
    (WordInvO cfg.setup.hmac index)
    (fun root query state => ledger_naturalG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root)
      lastO lastOf (lastO_render cfg.setup.source root) cfg.setup.source.crypto serverKid bounds refused query state)
    (fun root query state prior result supported => wordO_source_inv cfg index target query state prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported))
    (fun root query state prior result supported => wordO_program_inv cfg index target
      (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) query) state prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported))
    (fun root query state prior => wordO_lift cfg index target root query state prior.original)

theorem clientO_byte (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (root : RootOutput) {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (before : ClientStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before.2) :
    Prod.map id (projectClientO cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (clientO cfg index target cfg.setup.source.crypto serverKid bounds refused) work).run before) =
      (simulateQ (taggedClientB cfg index target serverKid bounds refused root) work).run (projectClientO cfg root before) :=
  (observerLayer cfg index target serverKid bounds refused).run root work before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.projectClientO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.projectClientO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.taggedClientB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.taggedClientB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.observerLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.observerLayer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO_byte
