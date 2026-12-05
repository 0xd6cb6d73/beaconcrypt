-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal
/-! Every current receive KDF/hash/open effect preserves the original attempted-writer journal because the literal receive adapter has no writer leaf. This exact free-tree law applies before every stateful native or CTX interpretation and retains all refusal, cached-slot and future-key branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {A : Type}
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) : (StateT.lift work) before = (fun reply => (reply, before)) <$> work :=
  bind_pure_comp _ _

/-- Each actual receive primitive forwards its exact native leaf and leaves the full journal unchanged. -/
theorem query (request : RawCtxSourceOpen.NativeSpec.Domain) (past : Frames) :
    (simulateQ PqxdhDeploymentNative.frameLog (RawCtxMixedOwner.receiveLift request)).run past =
      (fun reply => (reply, past)) <$> RawCtxMixedOwner.receiveLift request := by
  rcases request with request | (bytes | input)
  all_goals simp only [RawCtxMixedOwner.receiveLift, simulateQ_spec_query,
    PqxdhDeploymentNative.frameLog, StateT.run, lift_apply]
  all_goals rfl

/-- An arbitrary adaptive native receive-effect program retains its exact free tree and complete prior attempted-writer history. -/
theorem program (work : OracleComp RawCtxSourceOpen.NativeSpec A) (past : Frames) :
    (simulateQ PqxdhDeploymentNative.frameLog (simulateQ RawCtxMixedOwner.receiveLift work)).run past =
      (fun reply => (reply, past)) <$> simulateQ RawCtxMixedOwner.receiveLift work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query]
    simp only [bind_map_left]
    apply bind_congr
    intro reply
    exact ih reply past

/-- The complete literal owner receive adapter, including its current source opening controller, never fabricates or loses an attempted writer frame. -/
theorem adapter (work : OracleComp RawCtxWholeOwner.PrimitiveSpec A) (past : Frames) :
    (simulateQ PqxdhDeploymentNative.frameLog (simulateQ RawCtxMixedOwner.receiveAdapter work)).run past =
      (fun reply => (reply, past)) <$> simulateQ RawCtxMixedOwner.receiveAdapter work := by
  rw [RawCtxMixedOwner.receiveAdapter, QueryImpl.simulateQ_compose]
  exact program (simulateQ RawCtxSourceOpen.nativeAdapter work) past

/-- Actual deployment logging of every complete raw receive records the literal empty frame history while retaining its entire native result and all backend effects. -/
theorem logged (work : OracleComp RawCtxWholeOwner.PrimitiveSpec A) :
    PqxdhDeploymentNative.logged (simulateQ RawCtxMixedOwner.receiveAdapter work) =
      (fun reply => (reply, [])) <$> simulateQ RawCtxMixedOwner.receiveAdapter work := adapter work []

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.adapter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.adapter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.logged
