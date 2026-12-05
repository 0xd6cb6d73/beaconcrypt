-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Erase only the write-only private pool transcript, including its copies in collector snapshots. Native client, platform, pool keys, persistent root Book, query/reply bytes, positions and callback tags are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
abbrev RootState := Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace (RootState (n := n) (source := source) (P := P) (KemSK := KemSK))
abbrev SideState := RootState (n := n) (source := source) (P := P) (KemSK := KemSK) × Trace (n := n) (source := source) (P := P) (KemSK := KemSK)

def normalizeRoot (before : RootState (n := n) (source := source) (P := P) (KemSK := KemSK)) : RootState (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize before.1, before.2)

def normalizeRead (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root
    (RootState (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root (RootState (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  { before with before := normalizeRoot before.before, callbackStart := before.callbackStart.map normalizeRoot }

def normalizeTrace (before : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) : Trace (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  { before with roots := before.roots.map normalizeRead, opening := before.opening.map normalizeRoot }

def normalizeSide (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) : SideState (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (normalizeRoot before.1, normalizeTrace before.2)

/-- Normalizing private snapshot metadata preserves every newly returned optional root observation. -/
theorem newObs_normalize (before after : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs (normalizeTrace before) (normalizeTrace after) =
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before after := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixedReplies,
    normalizeTrace, List.length_map, ← List.map_drop, List.filter_map, List.map_map, Function.comp_def, normalizeRead]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.Backend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.Backend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.RootState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.RootState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.Trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.Trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.SideState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.SideState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.newObs_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.newObs_normalize
