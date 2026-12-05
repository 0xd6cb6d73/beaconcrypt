-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory
/-! A restricted public ideal interface has no raw application-byte reply. Its exact per-query source quotient retains coins, public hashes, full ciphertexts, nonce rejection and every malformed/modified/replayed raw effect. Equal-length, equally prefixed alternatives induce the same complete adaptive public ideal continuation. The actual global source client must still compile into this interface; that obligation is not assumed as a security theorem here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (State project payloadView sealPublic publicHash raw)

inductive Command where
  | coin (cardinality : Nat)
  | hash (query : CtxRO.Domain)
  | sealRecord (nonce : CtxNonce) (context : CtxRecordContext) (payload : Nat × Pqxdh.Bytes)
  | openRecord (bytes : Pqxdh.Bytes)

abbrev Spec : OracleSpec Command
  | .coin cardinality => unifSpec.Range cardinality
  | .hash _ => CtxDigest
  | .sealRecord _ _ _ => Option CtxRomRecord
  | .openRecord _ => Option (Nat × Pqxdh.Bytes)

noncomputable def handler (decode : RawDecoder) : QueryImpl Spec (StateT State ProbComp)
  | .coin cardinality => fun before => (fun value => (value, before)) <$> (unifSpec.query cardinality : ProbComp _)
  | .hash query => publicHash query
  | .sealRecord nonce context payload => sealPublic nonce context payload
  | .openRecord bytes => raw decode bytes

def command : ReceiveSpec.Domain → Command
  | .inl (.inl coin) => .coin coin
  | .inl (.inr (.inl query)) => .hash query
  | .inl (.inr (.inr input)) => .sealRecord input.nonce input.context (payloadView input.plaintext)
  | .inr bytes => .openRecord bytes

def reply (query : ReceiveSpec.Domain) : ReceiveSpec.Range query → Spec.Range (command query) :=
  match query with
  | .inl (.inl _) => id
  | .inl (.inr (.inl _)) => id
  | .inl (.inr (.inr _)) => id
  | .inr _ => Option.map payloadView

/-- Every request of the actual ordinary-random CTX source has exactly this restricted public reply and complete application-erased state. -/
theorem query_source (decode : RawDecoder) (query : ReceiveSpec.Domain) (before : ReceiveState) :
    Prod.map (reply query) project <$> (PqxdhRecordLiftCtxRandom.randomReplayImpl decode query).run before =
      (handler decode (command query)).run (project before) := by
  rcases query with (coin | (hash | input)) | bytes
  · simp only [PqxdhRecordLiftCtxRandom.randomReplayImpl, command, handler, reply, StateT.run,
      bind_pure_comp, Functor.map_map, Prod.map, id_eq]
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.hash_source hash before
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.seal_source input before
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.raw_source decode bytes before

/-- Prefixing a fixed assigned-ID header preserves exactly the source quotient of any equal-length application alternatives. -/
theorem prefixed_equal {Byte : Type} (header left right : List Byte) (width : header.length = 8)
    (same : left.length = right.length) : payloadView (header ++ left) = payloadView (header ++ right) := by
  apply Prod.ext
  · simp only [payloadView, List.length_append, same]
  · simp only [payloadView, List.take_append, width, Nat.sub_self, List.take_zero, List.append_nil]

/-- The entire future adaptive public ideal program has the same distribution for either admitted private alternative, with every hash/raw effect and terminal state retained. -/
theorem challenge_equal {A : Type} (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext)
    (left right : Pqxdh.Bytes) (sameLength : left.length = right.length) (samePrefix : left.take 8 = right.take 8)
    (next : Option CtxRomRecord → OracleComp Spec A) (before : State) :
    (simulateQ (handler decode) (do
      let record ← Spec.query (.sealRecord nonce context (payloadView left))
      next record)).run before =
    (simulateQ (handler decode) (do
      let record ← Spec.query (.sealRecord nonce context (payloadView right))
      next record)).run before := by
  rw [show payloadView left = payloadView right from Prod.ext sameLength samePrefix]

/-- The actual assigned-ID prefixed challenge is independent of the hidden application choice in this complete public ideal interface. -/
theorem prefixed_challenge_equal {A : Type} (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext)
    (header left right : Pqxdh.Bytes) (width : header.length = 8) (sameLength : left.length = right.length)
    (next : Option CtxRomRecord → OracleComp Spec A) (before : State) :
    (simulateQ (handler decode) (do
      let record ← Spec.query (.sealRecord nonce context (payloadView (header ++ left)))
      next record)).run before =
    (simulateQ (handler decode) (do
      let record ← Spec.query (.sealRecord nonce context (payloadView (header ++ right)))
      next record)).run before := by
  rw [prefixed_equal header left right width sameLength]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_equal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.challenge_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.challenge_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_challenge_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_challenge_equal
