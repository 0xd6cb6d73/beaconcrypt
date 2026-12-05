-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordDispatch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo
/-! The world-free live invariant relates only actual cached roots, retained capabilities and immutable private receipts. Literal roots keep the known constructor, atom roots keep their cached constructor, and unused total-map entries impose no condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativeSecretWord (Key)
open PqxdhSecretInputKdf (HmacSha512)

/-- Literal coordinates have their deterministic known handle; atom coordinates use the exact persistent cache binding. -/
noncomputable def KnownH (hmac : HmacSha512) (cache : RootOracleH.QueryCache) (key : Key) (handle : Handle) : Prop :=
  match key.word with
  | .literal value => handle = .known (RawCtxFreshChainCut.concreteChain
      (PqxdhSecretInputKdf.expandRoot hmac (PqxdhSecretInputKdf.extract hmac (key.head.toList ++ value.toList))))
  | .atom => cache (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key) = some handle

/-- Every live retained token is coherent with its own Native root map and the current persistent cache. -/
noncomputable def LiveKnownH {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (hmac : HmacSha512) (cache : RootOracleH.QueryCache) (native : NativeH n source P) : Prop :=
  ∀ entry ∈ native.server.sessions, ∀ ready, entry = some ready → KnownH hmac cache ready.reference (native.roots ready.reference)

/-- The local invariant includes current live references, historical pre-call maps and successful receipt replies, without interpreted bytes. -/
structure InvW {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (hmac : HmacSha512) (state : StateH n source P KemSK) : Prop where
  cacheKinds : ∀ message handle, state.2.1 message = some handle → rootReferenceKind handle
  live : LiveKnownH hmac state.2.1 state.1.1
  saved : ∀ entry ∈ state.1.2.2, LiveKnownH hmac state.2.1 entry.before.1
  replies : ∀ entry ∈ state.1.2.2, ∀ handle, entry.reply = some handle →
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.original ∧
      KnownH hmac state.2.1 (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key entry.original entry.word) handle

/-- Coherent root references are always known roots or the selected root, including aliases with equal bytes. -/
theorem KnownH_kind (hmac : HmacSha512) (cache : RootOracleH.QueryCache)
    (kinds : ∀ message handle, cache message = some handle → rootReferenceKind handle)
    (key : Key) (handle : Handle) (known : KnownH hmac cache key handle) : rootReferenceKind handle := by
  cases word : key.word with
  | literal value =>
      have equal : handle = .known (RawCtxFreshChainCut.concreteChain
        (PqxdhSecretInputKdf.expandRoot hmac (PqxdhSecretInputKdf.extract hmac (key.head.toList ++ value.toList)))) := by
        simpa only [KnownH, word] using known
      rw [equal]
      trivial
  | atom => exact kinds _ handle (by simpa only [KnownH, word] using known)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KnownH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KnownH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.LiveKnownH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.LiveKnownH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.InvW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.InvW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KnownH_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KnownH_kind
