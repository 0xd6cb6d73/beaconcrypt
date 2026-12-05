-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
/-! Actual archival Init authentication has only its possible shared hash. Native reference retention is pure local state work, including replay refusal, failure and divergence. These facts preserve the actual source operations rather than adding a callback resource premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationAuthenticationCompiler.program
open PqxdhRecordLiftInterface (EffectKind effectKind)
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}

/-- The exact actual Init authentication program emits no coins or administrative capabilities and at most its single request transcript hash. -/
theorem authentication_effect (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (kind : EffectKind) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet).IsQueryBoundP
      (fun query => effectKind query = kind) (if kind = .hash then 1 else 0) := by
  have actual : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet =
      RegistrationAuthenticationCompiler.program crypto verify pin packet := by
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv RegistrationAuthenticationCompiler.program
    apply congrArg (fun callbacks => simulateQ callbacks (RegistrationAuthenticationExecutor.begin pin packet))
    funext query
    cases query <;> rfl
  rw [actual]
  exact RegistrationAuthenticationHashBounds.program_bound (n := n) crypto verify pin packet kind

/-- The actual replay-aware native reference retention keeps all its complete state locally and makes no primitive draw. -/
theorem retained_draws_zero (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before).IsTotalQueryBound 0 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained, StateT.run]
  split <;> trivial

/-- World-external retention forwards that same pure source computation and emits no capability in any effect category. -/
theorem retained_effect (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (kind : EffectKind)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal (n := n)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready)).run before).IsQueryBoundP
      (fun query => effectKind query = kind) 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, StateT.run, ite_self] using
    (RegistrationWorldCoinCompiler.env_bound (n := n) _ 0 (retained_draws_zero ready before) kind)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.authentication_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.authentication_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retained_draws_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retained_draws_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retained_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retained_effect
