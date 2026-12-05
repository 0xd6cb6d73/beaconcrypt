-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService
/-! Every actual typed root request has an exact160-byte head and an opaque final32-byte word. This descriptor retains the real label and arbitrary source metadata. Its evaluation is a byte equality, separate from the cryptographic Extract interpretation and from whole-client independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
open RegistrationNativeSecretWord (Word Key)

def key (request : agreement.RootKdfRequest) (word : Word) : Key :=
  ⟨⟨(absBytes request.input).take 160, by simp⟩, word⟩

def request (original : agreement.RootKdfRequest) (word : Word)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) : agreement.RootKdfRequest :=
  {original with input := (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace original.input (PqxdhRootTableInitialization.rootArray (word.eval candidate)))}

/-- The evaluated symbolic key is the complete actual192-byte request, preserving its original160-byte source prefix. -/
theorem key_eval (original : agreement.RootKdfRequest) (word : Word) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    RegistrationNativeSecretWord.eval candidate (key original word) = absBytes (request original word candidate).input := by
  simp only [RegistrationNativeSecretWord.eval, key, request,
    RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes,
    PqxdhRootTableInitialization.rootArray_bytes, List.Vector.toList_mk]

/-- Evaluating the final word preserves the actual source root label and its fixed-label admission predicate. -/
theorem label (original : agreement.RootKdfRequest) (word : Word) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    (request original word candidate).info = original.info ∧
      (RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed (request original word candidate) ↔
        RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed original) := ⟨rfl, Iff.rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey.label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey.label
