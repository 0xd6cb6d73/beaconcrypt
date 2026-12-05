-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel
/-! The complete ordinal-indexed callback/get/archive/post language preserves the actual source seed bookkeeping under arbitrary stateful root replies. Every local source certificate is discharged internally; no caller field-frame policy or security-distance transfer is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (root : QueryImpl RootSpec (StateT Cache ProbComp)) (exposure : Bool)

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "actualAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "service" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup actualAmbient selected pairs publicKey challenge candidate root exposure

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps fields)
open RegistrationNativePlatformPublicAdapterArchivalWordLiteral (compile)

omit primitive in
private theorem post_known (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query)
      (RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
        RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed]
  | inr query =>
      cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
        RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed,
        RegistrationNativeSeedDelayFrames.ReadsSeed]

private theorem post_keeps (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain)
    (literal : AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK))) :
    Keeps (simulateQ service (compile (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query) literal)) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.program_keeps
    setup selected pairs publicKey challenge candidate root exposure checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _
    (RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_safe _ literal (post_known setup query))

/-- Each indexed callback, archive snapshot and post query preserves the actual native seed/use fields under arbitrary root replies. -/
theorem query (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.Spec (n := n) (source := source)).Domain) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain setup checks actualAmbient
      selected pairs publicKey challenge candidate selectedAccept root query) := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word] using
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.low_program
        setup selected pairs publicKey challenge candidate root
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed selectedAccept (.inl (ordinal, lowQuery)))
        checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query lowQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient]
    intro before result supported
    rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run] at supported
    simp only [mem_support_pure_iff] at supported
    cases supported
    rfl
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed] using
      post_keeps setup selected pairs publicKey challenge candidate root true checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer postQuery _

/-- The complete adaptive indexed language preserves native bookkeeping under any root/cache implementation. -/
theorem program (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.Spec (n := n) (source := source)) A) :
    Keeps (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain setup checks actualAmbient
      selected pairs publicKey challenge candidate selectedAccept root) work) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.program_keeps _
    (query setup selected pairs publicKey challenge candidate root checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept) work

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectIndexed.program
