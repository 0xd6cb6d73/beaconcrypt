-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly
/-! Exact private root-reply projections used to couple the word and actual observed clients. These are bookkeeping laws, not secrecy claims. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace
open PqxdhKemIndCca PqxdhSecretInputKdf
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
variable {T KemSK : Type}

/-- Evaluating the word descriptor keeps every exact optional reply, including none. -/
theorem project_replies (hmac : HmacSha512) (candidate : MlKemSharedSecret)
    (before : State (T := T) (KemSK := KemSK)) :
    (project hmac candidate before).2.2.map (·.reply) = before.2.2.map (·.reply) := by
  simp [project, evaluateRead, List.map_map]

/-- A fixed word root query appends its actual reply once to the private word trace. -/
theorem word_fixed_replies (before : WordBase (T := T) (KemSK := KemSK))
    (request : agreement.RootKdfRequest) (word : Word)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request) (past : List (WordRead T KemSK))
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request) :
    (wordTrace before (.inr (request, word)) reply past).map (·.reply) = past.map (·.reply) ++ [reply] := by
  simp [wordTrace, fixed]

/-- A fixed actual root query appends its actual reply once to the private actual trace. -/
theorem actual_fixed_replies (hmac : HmacSha512) (before : ActualBase (T := T) (KemSK := KemSK))
    (request : agreement.RootKdfRequest) (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (past : List (ActualRead T KemSK))
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request) :
    (actualTrace hmac before (.inr request) reply past).map (·.reply) = past.map (·.reply) ++ [reply] := by
  simp [actualTrace, fixed]

/-- A non-fixed word root request contributes no private observation. -/
theorem word_nonfixed_replies (before : WordBase (T := T) (KemSK := KemSK))
    (request : agreement.RootKdfRequest) (word : Word)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request) (past : List (WordRead T KemSK))
    (notFixed : ¬ RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request) :
    (wordTrace before (.inr (request, word)) reply past).map (·.reply) = past.map (·.reply) := by
  simp [wordTrace, notFixed]

/-- A non-fixed actual root request contributes no private observation. -/
theorem actual_nonfixed_replies (hmac : HmacSha512) (before : ActualBase (T := T) (KemSK := KemSK))
    (request : agreement.RootKdfRequest) (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (past : List (ActualRead T KemSK)) (notFixed : ¬ RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request) :
    (actualTrace hmac before (.inr request) reply past).map (·.reply) = past.map (·.reply) := by
  simp [actualTrace, notFixed]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.project_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.project_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.word_fixed_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.word_fixed_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.actual_fixed_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.actual_fixed_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.word_nonfixed_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.word_nonfixed_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.actual_nonfixed_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace.actual_nonfixed_replies
