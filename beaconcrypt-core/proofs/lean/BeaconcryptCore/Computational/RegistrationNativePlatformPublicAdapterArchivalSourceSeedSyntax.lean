-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceLocalFrame
import BeaconcryptCore.Computational.RegistrationNativeG3AuditWorldFrame
import BeaconcryptCore.PanicFreedom.PeerOwnership

/-! The literal physical Server completion requests only known-kernel installation. This is a source syntax certificate; no legacy hidden-material branch is classified as known and no entropy statement follows from this certificate alone. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax
open RegistrationNativeSeedDelayFrames (ReadsSeed)
open RegistrationNativePlatformCtxCompletionProgram (Spec)
variable {n : Nat}

def Allowed : (Spec n).Domain → Prop
  | .effect (.inr query) => ¬ ReadsSeed query
  | _ => True

def Leaf : (Spec n).Domain → Prop
  | .effect _ => False
  | _ => True

def LeafSpec (n : Nat) : OracleSpec {query : (Spec n).Domain // Leaf query} := fun query => (Spec n).Range query.1

def embed : QueryImpl (LeafSpec n) (OracleComp (Spec n)) := fun query => (Spec n).query query.1

def record : QueryImpl RegistrationRecordPrimitives.Spec (OracleComp (LeafSpec n)) := fun query =>
  (LeafSpec n).query ⟨.records query,trivial⟩
def sealing (request : record_effects.AeadSealRequest) : OracleComp (LeafSpec n) (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))) :=
  (LeafSpec n).query ⟨.seal request,trivial⟩
def hash (request : commitment.CommitmentTranscript) : OracleComp (LeafSpec n) RegistrationNativePlatformCommitment.HashReply :=
  (LeafSpec n).query ⟨.hash request,trivial⟩
def write (request : record_effects.RecordWriteRequest) : OracleComp (LeafSpec n) (RustM (core.option.Option (Slice U8))) :=
  (LeafSpec n).query ⟨.write request,trivial⟩
def sign : QueryImpl RegistrationSigningShared.Spec (OracleComp (LeafSpec n)) := fun query =>
  (LeafSpec n).query ⟨.signing query,trivial⟩
def encode (request : registration.SignedResponseView) : OracleComp (LeafSpec n) (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  (LeafSpec n).query ⟨.encode request,trivial⟩

private theorem leaf_program {A : Type} (work : OracleComp (LeafSpec n) A) : AllQueriesSatisfy (simulateQ embed work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure answer => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, embed, allQueriesSatisfy_query_bind_iff]
    refine ⟨?_,ih⟩
    rcases query with ⟨query, leaf⟩
    cases query <;> trivial

private theorem record_source (initial : registration.ServerInitialKdf) :
    simulateQ embed (RegistrationNativePlatformSourceRecord.fromInitialWithHash (record (n := n)) sealing hash write initial) =
      RegistrationNativePlatformSourceRecord.fromInitialWithHash RegistrationNativePlatformCtxCompletionProgram.record
        RegistrationNativePlatformCtxCompletionProgram.sealed RegistrationNativePlatformCtxCompletionProgram.hashed
        RegistrationNativePlatformCtxCompletionProgram.written initial := by
  have source := RegistrationNativePlatformSourceRecord.fromInitialWithHash_map (simulateQ_isMonadHom (embed (n := n)))
    record sealing hash write initial
  simp only [record, sealing, hash, write, simulateQ_spec_query, embed] at source ⊢
  convert source using 1; rfl

private theorem publication_source (pending : registration.ServerResponseHash) :
    simulateQ embed (RegistrationNativePlatformServerPublication.program (sign (n := n)) encode pending) =
      RegistrationNativePlatformServerPublication.program RegistrationNativePlatformCtxCompletionProgram.signed
        RegistrationNativePlatformCtxCompletionProgram.encoded pending := by
  have source := RegistrationNativePlatformBuildInterpret.Publication.program (simulateQ_isMonadHom (embed (n := n))) sign encode pending
  simp only [sign, encode, simulateQ_spec_query, embed] at source ⊢
  convert source using 1; rfl

/-- The only capability emitted by the literal physical publication installer carries its actual concrete kernel as known. -/
theorem install (control : pqxdh.ServerState) (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) :
    AllQueriesSatisfy (RegistrationNativePlatformServerCompletion.installWith
      (RegistrationNativePlatformCtxCompletionProgram.capability (n := n)) control published) Allowed := by
  obtain ⟨prepared,began⟩ := BeaconcryptCore.PanicFreedom.PeerOwnership.begin_peer_insert_total control published
  unfold RegistrationNativePlatformServerCompletion.installWith
  rw [began]
  cases prepared with
  | Err previous => simp only [RegistrationNativePlatformServerCompletion.continueResult, allQueriesSatisfy_pure]
  | Ok pending =>
    obtain ⟨keyId, requested⟩ := BeaconcryptCore.PanicFreedom.PeerOwnership.PeerInsert_request_total pending
    obtain ⟨parts, divided⟩ := BeaconcryptCore.PanicFreedom.PeerOwnership.PeerInsert_into_parts_total pending
    simp only [RegistrationNativePlatformServerCompletion.continueResult, requested,
      RegistrationNativePlatformServerCompletion.continueWith, divided,
      RegistrationNativePlatformCtxCompletionProgram.capability, allQueriesSatisfy_query_bind_iff,
      allQueriesSatisfy_pure]
    exact ⟨(fun impossible => impossible),fun _ => trivial⟩

/-- The actual record/hash/sign/encode/install controller excludes every hidden-kernel capability on every reply branch. -/
theorem program (control : pqxdh.ServerState) (initial : registration.ServerInitialKdf) :
    AllQueriesSatisfy (RegistrationNativePlatformCtxCompletionProgram.program (n := n) control initial) Allowed := by
  unfold RegistrationNativePlatformCtxCompletionProgram.program RegistrationNativePlatformSourceCompletion.fromInitialSource
  rw [← record_source]
  apply allQueriesSatisfy_bind (leaf_program _)
  intro recorded
  cases recorded with
  | fail error | div => simp only [RegistrationNativePlatformServerCompletion.continueResult, allQueriesSatisfy_pure]
  | ok recorded => cases recorded with
    | Err previous => simp only [RegistrationNativePlatformServerCompletion.continueResult, allQueriesSatisfy_pure]
    | Ok pending =>
      simp only [RegistrationNativePlatformServerCompletion.continueResult]
      rw [← publication_source]
      apply allQueriesSatisfy_bind (leaf_program _)
      intro published
      cases published with
      | fail error | div => simp only [allQueriesSatisfy_pure]
      | ok published => cases published with
        | Err previous => simp only [allQueriesSatisfy_pure]
        | Ok completed => exact install control completed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSyntax.program
