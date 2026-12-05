-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotProvider

/-! Local frontend metadata retains every original field and its source-only passive record history. Its World remains in the reached native state until the original fresh-current commit. This separation preserves historical root snapshots taken while a local frontend body is running. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth

/-- The original local metadata carrier, with its existing passive marker list represented symbolically. -/
structure Env where
  auxiliary : RegistrationServerRoleBackend.State
  requests : List RegistrationAgreementExecutor.Request
  recordRequests : SourceValue (List RegistrationWorldAgreement.RecordCall)
  receipts : List RegistrationSigningShared.Receipt

/-- Source restoration evaluates passive markers in the same actual local cache snapshot. -/
def projectEnv (key : CtxKey) (cache : CtxRO.QueryCache) (before : Env) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH :=
  ⟨before.auxiliary, before.requests, before.recordRequests key cache, before.receipts⟩

/-- The actual frontend body receives only local metadata; the complete World stays in Native. -/
def envPart {n : Nat} (before : Environment n) : Env :=
  ⟨before.auxiliary, before.requests, before.recordRequests, before.signing⟩

/-- Local metadata commits over the fresh reached World without overwriting any source effect. -/
def withEnv {n : Nat} (before : Environment n) (after : Env) : Environment n :=
  {before with
    auxiliary := after.auxiliary
    requests := after.requests
    recordRequests := after.recordRequests
    signing := after.receipts}

/-- The actual source metadata projection uses its owning World's exact cache cut. -/
theorem env_part_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache) (before : Environment n) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH (projectEnvironment key cache before) =
      projectEnv key (Cache.restrict key before.world.primitive.2 cache) (envPart before) := rfl

/-- Source restoration commutes with the complete fresh-World metadata commit. -/
theorem with_env_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : Environment n) (after : Env) :
    projectEnvironment key cache (withEnv before after) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH (projectEnvironment key cache before)
        (projectEnv key (Cache.restrict key before.world.primitive.2 cache) after) := rfl

/-- Every original local metadata field is restored by its get/put pair. -/
theorem env_part_with_env {n : Nat} (before : Environment n) (after : Env) :
    envPart (withEnv before after) = after := by cases after; rfl

/-- Metadata commit retains the full reached storage/primitive/cache/seed/used World. -/
theorem with_env_world {n : Nat} (before : Environment n) (after : Env) :
    (withEnv before after).world = before.world := rfl

/-- The original root-reference frontend has its unchanged control, pin, consumed set and session table. -/
def frontendPart {n : Nat}
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (Environment n)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State :=
  ⟨before.control, before.pin, before.consumed, before.sessions, ()⟩

/-- Frontend commit preserves the exact reached complete environment. -/
def withFrontend {n : Nat}
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (Environment n))
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (Environment n) :=
  ⟨after.control, after.pin, after.consumed, after.sessions, before.world⟩

/-- The complete public frontend getter agrees with the literal original source. -/
theorem frontend_part_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPartH (projectNative key cache before).server =
      frontendPart before.server := rfl

/-- Frontend source commit keeps the original fresh environment and every other native field. -/
theorem with_frontend_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : Native n source P)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    projectNative key cache {before with server := withFrontend before.server after} =
      {projectNative key cache before with server :=
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH (projectNative key cache before).server after} := rfl

/-- All original frontend coordinates survive the actual get/put pair. -/
theorem frontend_part_with_frontend {n : Nat}
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (Environment n))
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    frontendPart (withFrontend before after) = after := by cases after; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.envPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.envPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.env_part_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.env_part_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_env_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_env_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.env_part_with_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.env_part_with_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_env_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_env_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_part_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_part_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_frontend_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_part_with_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_part_with_frontend

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.with_env_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnvironment,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withEnv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withEnv excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
