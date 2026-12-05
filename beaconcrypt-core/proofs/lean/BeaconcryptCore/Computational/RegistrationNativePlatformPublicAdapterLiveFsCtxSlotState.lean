-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotCache

/-! Slot material and source-only primitive coordinates represent complete original storage. Every peer, owner, attempted frame, seed, role marker, native field, provider and historical root receipt is retained. Historical cache domains are interpreted against the authoritative source cache; private counters and passive record markers are interpreted in the same formal selected key and snapshot cache. The cell world and public request interface remain the original ones. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- An original source-only coordinate is restored in the formal key and its own historical cache. -/
abbrev SourceValue (A : Type) := CtxKey → CtxRO.QueryCache → A

/-- Existing native counters and actual cache domain retain every private reached-state distinction. -/
abbrev Primitive := SourceValue PqxdhRecordLiftWorld.Counts × Cache.Cut

/-- The complete original stored record state with directional slot kernels and represented primitive fields. -/
structure RecordState (n : Nat) where
  server : Option (Server Kernel)
  owners : List (Phase Kernel)
  ownerRaw : Nat → Nat
  produced : List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame)
  primitive : Primitive
  seeds : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)
  used : PqxdhRecordLiftInterface.Slot n → PqxdhRecordLiftInterface.Role → Bool

/-- The original persistent environment fields, with only their record representation changed. -/
structure Environment (n : Nat) where
  auxiliary : RegistrationServerRoleBackend.State
  requests : List RegistrationAgreementExecutor.Request
  recordRequests : SourceValue (List RegistrationWorldAgreement.RecordCall)
  world : RecordState n
  signing : List RegistrationSigningShared.Receipt

/-- Every native field is retained with the original root-reference table and platform state. -/
structure Native (n : Nat) (source : RegistrationNativeMldsa.Source) (P : Type) where
  server : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (Environment n)
  beacons : RegistrationNativeBeaconFrontend.State source
  parsedAccepts : Nat
  roots : RegistrationNativeSecretWord.Key → Handle
  platform : P

/-- A root receipt retains its complete pre-call native/provider state, request, word and optional handle. -/
structure WordRead (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) where
  before : Native n source P × RegistrationNativeSecretWordKemProvider.State KemSK
  original : agreement.RootKdfRequest
  word : RegistrationNativeSecretWord.Word
  reply : Option Handle

/-- Original Word state association, including all permanent root receipts. -/
abbrev WordState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  Native n source P × (RegistrationNativeSecretWordKemProvider.State KemSK × List (WordRead n source P KemSK))

/-- The original private root cache keeps its complete actual state and ordinal. -/
abbrev State (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  WordState n source P KemSK × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH

/-- Every inactive owner and every established shell is preserved by kernel interpretation. -/
def projectPhase (key : CtxKey) : Phase Kernel →
    Phase RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (projectKernel key kernel)

/-- Source interpretation changes only represented kernels and primitive fields, retaining the entire record state. -/
def projectRecord {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache) (before : RecordState n) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n :=
  ⟨before.server.map (fun server =>
      ⟨server.sender, RawCtxGenericRoleStorage.mapServer (projectKernel key) server.records⟩),
    before.owners.map (projectPhase key), before.ownerRaw, before.produced,
    (before.primitive.1 key (Cache.restrict key before.primitive.2 cache),
      Cache.restrict key before.primitive.2 cache), before.seeds, before.used⟩

/-- Source restoration preserves all original environment logs and the complete interpreted record state. -/
def projectEnvironment {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache) (before : Environment n) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvironmentH n :=
  ⟨before.auxiliary, before.requests,
    before.recordRequests key (Cache.restrict key before.world.primitive.2 cache),
    projectRecord key cache before.world, before.signing⟩

/-- Root sessions, replay data, frontend owners, root references and platform survive native restoration verbatim. -/
def projectNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P :=
  ⟨⟨before.server.control, before.server.pin, before.server.consumed, before.server.sessions,
      projectEnvironment key cache before.server.world⟩,
    before.beacons, before.parsedAccepts, before.roots, before.platform⟩

/-- Each old receipt uses its own retained cache domain and private counters, rather than current native fields. -/
def projectRead {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : WordRead n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordReadH n source P KemSK :=
  ⟨(projectNative key cache before.before.1, before.before.2), before.original, before.word, before.reply⟩

/-- Native, provider and chronological receipt coordinates retain their original association. -/
def projectWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : WordState n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordStateH n source P KemSK :=
  (projectNative key cache before.1, (before.2.1, before.2.2.map (projectRead key cache)))

/-- The full original handle Word carrier is reconstructed, including its unchanged private root cache. -/
def projectState {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (projectWord key cache before.1, before.2)

/-- All original non-kernel record fields and both complete primitive coordinates survive restoration. -/
theorem project_record_fields {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache) (before : RecordState n) :
    (projectRecord key cache before).ownerRaw = before.ownerRaw ∧
    (projectRecord key cache before).produced = before.produced ∧
    (projectRecord key cache before).primitive.1 =
      before.primitive.1 key (Cache.restrict key before.primitive.2 cache) ∧
    (projectRecord key cache before).primitive.2 = Cache.restrict key before.primitive.2 cache ∧
    (projectRecord key cache before).seeds = before.seeds ∧
    (projectRecord key cache before).used = before.used := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The exact passive callback history uses the same historical cache as its complete world. -/
theorem project_environment_fields {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache) (before : Environment n) :
    (projectEnvironment key cache before).auxiliary = before.auxiliary ∧
    (projectEnvironment key cache before).requests = before.requests ∧
    (projectEnvironment key cache before).recordRequests =
      before.recordRequests key (Cache.restrict key before.world.primitive.2 cache) ∧
    (projectEnvironment key cache before).world = projectRecord key cache before.world ∧
    (projectEnvironment key cache before).signing = before.signing := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Current native restoration preserves every original root, frontend, replay and platform coordinate. -/
theorem project_native_fields {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) :
    (projectNative key cache before).server.control = before.server.control ∧
    (projectNative key cache before).server.pin = before.server.pin ∧
    (projectNative key cache before).server.consumed = before.server.consumed ∧
    (projectNative key cache before).server.sessions = before.server.sessions ∧
    (projectNative key cache before).beacons = before.beacons ∧
    (projectNative key cache before).parsedAccepts = before.parsedAccepts ∧
    (projectNative key cache before).roots = before.roots ∧
    (projectNative key cache before).platform = before.platform := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Historical restoration keeps the exact old native/provider pair and every literal receipt field. -/
theorem project_read_fields {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : WordRead n source P KemSK) :
    (projectRead key cache before).before = (projectNative key cache before.before.1, before.before.2) ∧
    (projectRead key cache before).original = before.original ∧
    (projectRead key cache before).word = before.word ∧
    (projectRead key cache before).reply = before.reply := ⟨rfl, rfl, rfl, rfl⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.SourceValue' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.SourceValue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Primitive' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Primitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.WordRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.WordRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.WordState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.WordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPhase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnvironment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnvironment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_record_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_record_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_environment_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_environment_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_native_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_native_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState excludes [
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
