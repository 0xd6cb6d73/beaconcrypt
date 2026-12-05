-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative
/-! The real CBOR/refusal shell reads only original route, owner, sender and sequence fields. It is independent of every opaque selected material slot. Refusal precedes the actual World implementation, and native transport retains the full callback result, World and platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative (M)
variable {n : Nat} {P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

def shell (before : State n) : CborRecordWorldClient.Shell :=
  ⟨before.server.map fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map fun peer => peer.kernel.control.send_sequence.val⟩,
    fun owner => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established ownerShell kernel => some ⟨ownerShell.identityKeyId, kernel.control.send_sequence.val⟩⟩

noncomputable def guarded (implementation : QueryImpl (WorldSpec n) (M n P)) :
    QueryImpl (WorldSpec n) (M n P) := fun query before =>
  match CborRecordWorldClient.refusal query (shell before) with
  | some reply => pure (reply, before)
  | none => (implementation query).run before

/-- Native interpretation preserves every field read by the actual source CBOR cursor and refusal gate. -/
theorem shell_source (key : RootOutput) (before : State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell (native key before) = shell before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell shell
  simp only [native, Option.map_map, List.getElem?_map, Option.bind_map]
  congr 1
  · congr 1
    funext server
    simp only [Function.comp_def, nativeServer, RawCtxGenericRoleStorage.nativeServer, Option.map_map]
    rfl
  · funext owner
    cases found : before.owners[owner]? with
    | none => rfl
    | some phase => cases phase <;> rfl

/-- The same original refusal outcome is chosen without inspecting a selected key or complete skipped-material slot. -/
theorem refusal_source (key : RootOutput) (query : (WorldSpec n).Domain) (before : State n) :
    CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell (native key before)) =
      CborRecordWorldClient.refusal query (shell before) := by rw [shell_source]

/-- A proved actual World handler law transports through the original source CBOR/refusal gate with the entire persistent platform coordinate retained. -/
theorem guarded_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (key : RootOutput) (implementation : QueryImpl (WorldSpec n) (M n P))
    (realized : ∀ query (before : State n) (previous : P),
      (fun result => ((result.1.1, native key result.1.2), result.2)) <$>
        ((implementation query).run before).run previous =
          ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler setup codec reserve route query).run (native key before)).run previous)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (fun result => ((result.1.1, native key result.1.2), result.2)) <$>
      (((guarded implementation) query).run before).run previous =
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route query).run (native key before)).run previous := by
  cases refused : CborRecordWorldClient.refusal query (shell before) with
  | none =>
    simpa only [guarded, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded,
      StateT.run, shell_source, refused] using realized query before previous
  | some reply =>
    simp only [guarded, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded,
      StateT.run, shell_source, refused, pure_apply, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.refusal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.refusal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.guarded_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.guarded_source
