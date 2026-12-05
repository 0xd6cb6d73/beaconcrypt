-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
import BeaconcryptCore.Computational.PqxdhCorrelatedExtractFamily
/-! Actual source-shaped symbolic root requests use the existing correlated Extract family at the literal128-byte public coordinates. Literal words remain actual fixed-HMAC evaluation; opaque atoms use the one family oracle. The concrete real family retains the complete original192-byte input and fixed PQXDH label. This is an explicit primitive term, not an equation between public fixed HMAC and a random oracle. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily
open RegistrationNativeSecretWord (Word)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExtractFamily (FamilySpec Message familyInput)

def message (request : agreement.RootKdfRequest) : Message :=
  ⟨((absBytes request.input).take 160).drop 32, by simp⟩

def Admitted (request : agreement.RootKdfRequest) : Prop :=
  RegistrationNativePlatformPublicAdapterArchivalRootQueries.Admitted (.root request)
instance (request : agreement.RootKdfRequest) : Decidable (Admitted request) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Source admission supplies the exact FF32 first block and remaining128-byte public coordinates. -/
theorem head_source (request : agreement.RootKdfRequest) (admitted : Admitted request) :
    (absBytes request.input).take 160 = Pqxdh.padFF32 ++ (message request).toList := by
  have split := (List.take_append_drop 32 ((absBytes request.input).take 160)).symm
  simpa only [List.take_take, Nat.min_eq_left (by decide : 32 ≤ 160), admitted.1, message, List.Vector.toList_mk] using split

/-- The ordinary family's hidden suffix is exactly the source root request's opaque final32-byte word. -/
theorem family_input (request : agreement.RootKdfRequest) (admitted : Admitted request)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    familyInput (message request) candidate =
      absBytes (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request request .atom candidate).input := by
  simp only [familyInput, RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request,
    RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes, Word.eval,
    PqxdhRootTableInitialization.rootArray_bytes, head_source request admitted, List.append_assoc]

def prk (hmac : HmacSha512) (request : agreement.RootKdfRequest) : Word → OracleComp FamilySpec HmacBlock
  | .literal value => pure (extract hmac ((absBytes request.input).take 160 ++ value.toList))
  | .atom => FamilySpec.query (.inr (message request))

/-- Real-family interpretation returns actual fixed zero-salt Extract at the complete original source input. -/
theorem prk_real (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (admitted : Admitted request) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate) (prk hmac request word) =
      pure (extract hmac (absBytes (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request request word candidate).input)) := by
  cases word with
  | literal value =>
    simp only [prk, simulateQ_pure, RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request,
      RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes, Word.eval,
      PqxdhRootTableInitialization.rootArray_bytes]
  | atom =>
    simp only [prk, simulateQ_spec_query, PqxdhCorrelatedExtractFamily.realImpl, QueryImpl.add_apply_inr,
      PqxdhCorrelatedExtractFamily.evaluate, family_input request admitted]

def root (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    OracleComp FamilySpec (core.option.Option (Array Std.U8 32#usize)) :=
  if Admitted request then
    (fun derived => .Some (PqxdhRootTableInitialization.rootArray (expandRoot hmac derived))) <$> prk hmac request word
  else pure .None

/-- The concrete family real branch returns the same actual source HKDF root under its existing functional SourceRootCorrect equation. -/
theorem root_real (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (request : agreement.RootKdfRequest) (word : Word)
    (admitted : Admitted request) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate) (root hmac request word) =
      pure (.Some (RegistrationAgreementShared.rootResponse source.crypto
        (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request request word candidate))) := by
  rw [root, ite_eq_left admitted, simulateQ_map, prk_real hmac request word admitted, map_pure,
    RegistrationNativePlatformPublicAdapterArchivalRootService.root_source source hmac correct
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request request word candidate) admitted.2]

/-- The real-family reply equals the actual recorded root service for every incoming private cache and receipt history; no cache reset or ROM interpretation is used. -/
theorem root_recorded_real (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (request : agreement.RootKdfRequest) (word : Word)
    (admitted : Admitted request) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate) (root hmac request word) =
      Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter source hmac
        (PqxdhJointDhExtractFamily.actualExtract hmac)
          (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request request word candidate)).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootService.real_reply source hmac correct]
  exact root_real source hmac correct request word admitted candidate

def FamilyQuery : FamilySpec.Domain → Prop
  | .inl _ => False
  | .inr _ => True
instance : DecidablePred FamilyQuery
  | .inl _ => inferInstanceAs (Decidable False)
  | .inr _ => inferInstanceAs (Decidable True)

/-- One actual root callback makes at most one full64-byte family query, and literal or malformed requests make none. -/
theorem root_queries (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    (root hmac request word).IsQueryBoundP FamilyQuery 1 := by
  unfold root
  split <;> cases word <;> simp [prk, isQueryBoundP_map_iff, isQueryBoundP_query_iff, FamilyQuery]

def CoinQuery : FamilySpec.Domain → Prop
  | .inl _ => True
  | .inr _ => False
instance : DecidablePred CoinQuery
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr _ => inferInstanceAs (Decidable False)

/-- The client root wrapper does not sample the hidden family key or a replacement candidate; it issues no uniform query. -/
theorem root_coins (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    (root hmac request word).IsQueryBoundP CoinQuery 0 := by
  unfold root
  split <;> cases word <;> simp [prk, isQueryBoundP_map_iff, isQueryBoundP_query_iff, CoinQuery]

/-- The primitive interface submits the exact128-byte family message; its response and source input retain64 and192 bytes respectively. -/
theorem operand_bills (request : agreement.RootKdfRequest) (reply : HmacBlock)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    (message request).toList.length = 128 ∧ reply.toList.length = 64 ∧
      (familyInput (message request) candidate).length = 192 := by
  simp [PqxdhCorrelatedExtractFamily.familyInput_length]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.head_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.head_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.family_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.family_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.prk_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.prk_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_recorded_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_recorded_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.operand_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.operand_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily
