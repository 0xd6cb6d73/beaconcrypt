-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationAuthenticationExecution
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram
import BeaconcryptCore.Refinement.RegistrationAuthenticationParsedIdentity
/-! The actual Init authentication controller retains the decoded packet's identity in both its authenticated registration and populated binding. These functional parsing facts hold for every actual callback response and do not infer a secret from a public key. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
open BeaconcryptCore.Refinement
open RegistrationAuthentication RegistrationInbound RegistrationAuthenticationFlow
open RegistrationAuthenticationParsedIdentity (Matches Invariant ReplyValid)
attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

private theorem reply_matches {pin : session.ServerAuthenticationPin} (packet : registration.InitPacket) (events : List Event)
    {before after : registration.InitAuthentication} {event : Event}
    (retainedPrefix : Prefix pin packet events before) (edge : Step before event after)
    (prior : Invariant (Matches packet.identity_key) before) : ReplyValid (Matches packet.identity_key) before event := by
  cases edge with
  | hash => trivial
  | ed25519 pending opened final actual =>
    cases opened with
    | none => trivial
    | some bytes =>
      cases retainedPrefix with
      | pq _ _ packetSame _ _ _ | pre _ _ _ packetSame _ _ _ _ | oneTime _ _ _ _ packetSame _ _ _ _ _ =>
        simpa only [Invariant, ReplyValid, packetSame, ownedFields] using prior

/-- The same original packet identity is retained by every reached phase, independently of the primitive replies. -/
theorem run_matches {pin : session.ServerAuthenticationPin} (packet : registration.InitPacket)
    {start final : registration.InitAuthentication} {events : List Event}
    (run : Run start events final) (retainedPrefix : Prefix pin packet [] start)
    (prior : Invariant (Matches packet.identity_key) start) : Invariant (Matches packet.identity_key) final := by
  induction run with
  | refl => exact prior
  | step previous edge ih =>
    exact RegistrationAuthenticationParsedIdentity.progress (Matches packet.identity_key) edge ih
      (reply_matches packet _ (run_preserves_prefix previous retainedPrefix) edge ih)

/-- Every complete actual Init execution retains the same decoded identity in both authenticated source fields. -/
theorem executed (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (events : List Event) (authenticated : registration.AuthenticatedInit)
    (execution : Executes pin packet events (.Accepted authenticated)) :
    Matches packet.identity_key authenticated.registration.beacon_identity_public_key ∧
      authentication.OwnedInitFields.identity_public_key authenticated.binding.init_fields =
        .ok authenticated.registration.beacon_identity_public_key := by
  obtain ⟨initial, started, ran⟩ := execution
  obtain ⟨first, firstRun, samePacket, pinSame, _input⟩ := begin_init_exact pin packet
  have initialEq : initial = .HashRequested first := RustM.ok.inj (started.symm.trans firstRun)
  have retainedPrefix : Prefix pin packet [] initial := by rw [initialEq]; exact Prefix.hash first samePacket pinSame
  have original := run_matches packet ran retainedPrefix
    (RegistrationAuthenticationParsedIdentity.initial (Matches packet.identity_key) pin packet initial started)
  exact original

/-- The literal interpreted authentication executor derives both exact identity fields internally while retaining the full original backend state. -/
theorem interpreted {S : Type} (implementation : QueryImpl RegistrationAuthenticationExecutor.Spec (StateT S ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : S) (events : List Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((simulateQ implementation (RegistrationAuthenticationExecutor.begin pin packet)).run before)) :
    Matches packet.identity_key authenticated.registration.beacon_identity_public_key ∧
      authentication.OwnedInitFields.identity_public_key authenticated.binding.init_fields =
        .ok authenticated.registration.beacon_identity_public_key :=
  executed pin packet events authenticated
    (RegistrationAuthenticationExecutor.simulated_begin_sound implementation pin packet events (.Accepted authenticated) before after supported)
/-- Matching the actual copied bytes to a public encoded identity fixes the exact native verification key, without public-key injectivity. -/
theorem public_key (encoded : Array U8 33#usize) (key : Array U8 32#usize)
    (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey)
    (matching : Matches encoded key)
    (encoding : PqxdhRefinement.absBytes encoded = PqxdhEd25519EufCma.encodedIdentity publicKey) :
    key = PqxdhRootTableInitialization.rootArray publicKey := by
  have actual := RegistrationAuthenticationParsedIdentity.untag encoded key matching
  rcases PqxdhRefinement.untag_sign_key_abs encoded with ⟨copied, called, parsed⟩ | ⟨called, _parsed⟩
  · have equal : copied = key := by
      have value := RustM.ok.inj (called.symm.trans actual)
      cases value
      rfl
    subst copied
    have expected : Pqxdh.parseSigTag (PqxdhRefinement.absBytes encoded) = some publicKey.toList := by
      simp [encoding, PqxdhEd25519EufCma.encodedIdentity, Pqxdh.parseSigTag, Pqxdh.tagSig]
    apply Subtype.ext
    apply (PqxdhRefinement.absBytes_inj_iff _ _).mp
    rw [PqxdhRootTableInitialization.rootArray_bytes]
    exact Option.some.inj (parsed.symm.trans expected)
  · cases RustM.ok.inj (actual.symm.trans called)

/-- The actual shared-World authentication callback derives both native identity fields from its literal source executor. -/
theorem world {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : PqxdhRecordLiftWorld.State n) (events : List Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before)) :
    Matches packet.identity_key authenticated.registration.beacon_identity_public_key ∧
      authentication.OwnedInitFields.identity_public_key authenticated.binding.init_fields =
        .ok authenticated.registration.beacon_identity_public_key := by
  unfold RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  exact interpreted _ pin packet before after events authenticated supported

/-- The literal current source authentication callback retains the exact packet identity through the original platform-coin lifting and complete poststate. -/
theorem source {n : Nat} {I KemSK Reader Response P : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : RegistrationServerFrontendCompiler.State n) (previous next : P)
    (events : List Event) (authenticated : registration.AuthenticatedInit)
    (supported : ((.ok (events, .Accepted authenticated), after), next) ∈ support
      (((RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformMldsaProgram.coins
        setup codec route verify pin packet).run before).run previous)) :
    Matches packet.identity_key authenticated.registration.beacon_identity_public_key ∧
      authentication.OwnedInitFields.identity_public_key authenticated.binding.init_fields =
        .ok authenticated.registration.beacon_identity_public_key := by
  rw [RegistrationNativePlatformSourceAccept.authenticate_run] at supported
  simp only [RegistrationNativePlatformMldsaProgram.lift_coins,
    StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq : actual.1 = .ok (events, .Accepted authenticated) := congrArg (fun value => value.1.1) same
  change (actual.1, actual.2) ∈ _ at called
  rw [replyEq] at called
  exact world setup codec route verify pin packet before.world.world.1 actual.2 events authenticated called


end BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.run_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.run_matches

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.executed

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.public_key

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.world

/-- info: 'BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields.source
