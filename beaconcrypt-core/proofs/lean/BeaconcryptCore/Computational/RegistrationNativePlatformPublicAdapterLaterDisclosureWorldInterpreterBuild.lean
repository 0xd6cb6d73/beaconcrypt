-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformServerRestrictedService
/-! World-external counterpart of the later-disclosure entry Build callback.

The entry Build `EntryCallbacksBuild.build` runs the monad-generic one-use root-reference frontend `RootReferenceFrontend.build` over the Local World: the stored-pin read, the `.peerPresent` occupancy capability, the AD transcript hash through the shared World `.hash` cache (`RootReferenceFrontendSource.adHash`), the platform peer reservation (only after a successful AD phase), and a completion service that reads the 108-byte entry stored at Accept and runs the first record, publication and installation against the record World. Here the same frontend program is instantiated in a World-external monad, `StateT (SigningCompiler.State P) (OracleComp (EnvEffects n))` (signing receipts and platform), with:

* `adHashEnv`: the AD transcript hash as the EnvEffects `.hash` capability (mirror of `RootReferenceFrontendSource.adHash`);
* the pure stored pin (dc5: `RegistrationNativeServerPinRecompute.native_exact`);
* `.peerPresent` as an EnvEffects query, the peer reservation on the platform with EnvEffects coins;
* the completion service `service`, which reads the entry of the taken reference from the entry table exactly as `EntryCallbacksBuild.entryService` (no entry: the unchanged control is returned) and runs Codex's World-external first-record/publication/installation program `RegistrationNativePlatformServerRestrictedService.branch` (record and AEAD sealing, CTX commitment hash, ML-DSA signing, encoding, peer installation), whose restricted effects are emitted as EnvEffects queries and whose public coins are EnvEffects coins.

In known mode the completion uses `Choice.known output`; for a reference to which the slot choice `hide` assigns a World slot (in the World client `hide = slotOf hidden`, `WorldInterpreterLeaves`), it uses Codex's hidden branch `Choice.hidden ⟨slot, material⟩` with the material half of the same entry, which installs the World-hidden slot instead of the concrete kernel. That is the Server half of the kernel site. World-internal instrumentation (the native KDF/AEAD call counters and the record request log of the Local World) is not replayed by the environment; it belongs to the World and is projected by the commutation work packages. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output)
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePairedChoice (Choice)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (Service)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The World-external Build monad: signing receipts and platform (`RegistrationNativePlatformBoundCompiler.PublicState`, `C/RegistrationNativePlatformBoundCompiler.lean:20`) over restricted environment effects. -/
abbrev M (n : Nat) (P : Type) := StateT (RegistrationNativePlatformBoundCompiler.PublicState P) (Env n)

/-- Mirror of the AD transcript hash `RootReferenceFrontendSource.adHash` (`C/RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.lean:36`): the shared World `.hash` capability as an EnvEffects query. -/
noncomputable def adHashEnv : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (Env n) := fun request => do
  let digest ← (EnvEffects n).query (.inr (.hash (RegistrationInputs.hashBytes request)))
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

/-- The dc5 stored pin: selection returns the stored pin unchanged and touches no World coordinate (`RegistrationNativeServerPinRecompute.native_exact`, `C/RegistrationNativeServerPinRecompute.lean:45`). -/
def pin (current : session.ServerAuthenticationPin) : M n P (RustM (core.option.Option session.ServerAuthenticationPin)) :=
  pure (.ok (.Some current))

/-- The occupancy capability `.peerPresent` (`RegistrationNativePlatformServerCompletion.capability`, `C/RegistrationNativePlatformServerCompletion.lean:80`) as an EnvEffects query. -/
def present (keyId : U64) : M n P Bool := StateT.lift ((EnvEffects n).query (.inr (.peerPresent keyId)))

/-- Platform peer reservation with EnvEffects coins (the entry Build lifts `reservePeer` onto the platform coordinate). -/
noncomputable def reserve (reservePeer : StateT P ProbComp Bool) : M n P Bool := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> coins (reservePeer.run before.2)

/-- The restricted effects of Codex's World-external compilers (`RegistrationNativePlatformEffectCompiler.Spec` = EnvEffects plus public coins, `C/RegistrationNativePlatformEffectCompiler.lean:15`) as EnvEffects queries; public coins become EnvEffects coins. -/
def effect : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (Env n)
  | .inl query => (EnvEffects n).query query
  | .inr coin => (EnvEffects n).query (.inl coin)

/-- A Codex World-external program with its restricted effects emitted through `effect`. -/
noncomputable def collapse {S α : Type} (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) α) :
    StateT S (Env n) α := fun before => simulateQ effect (work.run before)

/-- The completion choice of a reference: the concrete 108-byte entry, or (hidden mode, atom reference with a World slot) Codex's World-hidden reference with the material half of that entry (`PqxdhDeploymentHiddenLayout.splitOutput`). -/
def choiceOf (slot : Option (Slot n)) (output : Output) : Choice n :=
  match slot with
  | none => .known output
  | some chosen => .hidden ⟨chosen, (PqxdhDeploymentHiddenLayout.splitOutput output).1⟩

section Concrete
variable [primitive : AdapterSealPrimitive.Operations]

/-- Mirror of the entry-fed completion service `EntryCallbacksBuild.entryService` (`C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.lean:92`): the entry of the taken reference, then Codex's World-external first record, publication and installation `RegistrationNativePlatformServerRestrictedService.branch` (`C/RegistrationNativePlatformServerRestrictedService.lean:21`); no entry returns the unchanged control. -/
noncomputable def service (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (Slot n)) (source : FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (e : State n mlSource KemSK P) : Service (M n P) (alloc.vec.Vec U8) := fun control reference initial =>
  match lookup source hmac e.entries reference with
  | some output => collapse (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign
      writer control initial (choiceOf (hide e reference) output))
  | none => pure (.ok (.Err control))

/-- Mirror of the executable entry Build frontend `EntryCallbacksBuild.frontend` (`…EntryCallbacksBuild.lean:360`): the actual monad-generic root-reference frontend `RootReferenceFrontend.build` (`C/RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.lean:42`) with the World-external leaves. -/
noncomputable def frontend (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (Slot n)) (source : FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (e : State n mlSource KemSK P) (handle : Nat) (application : Option (Slice U8)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (M n P) (Reply (alloc.vec.Vec U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => StateT.lift (adHashEnv request)) pin (reserve reservePeer) present
    (service hide source view failure allocation erased helper sign writer hmac e) handle application

/-- World-external entry Build: mirror of `EntryCallbacksBuild.buildLocal`/`build` (`…EntryCallbacksBuild.lean:382-401`). The frontend runs on the stored frontend, the signing receipts of the Local World and the platform; frontend, receipts and platform are written back, the in-flight keys follow the one-use take exactly as in the entry Build, and every other coordinate (including the record World coordinate) is kept. -/
noncomputable def build (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (Slot n)) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) :
    StateT (State n mlSource KemSK P) (Env n) (RustM (Option (U64 × alloc.vec.Vec U8))) := fun before =>
  (fun result => (result.1.1, { before with
      front := result.1.2
      world := { before.world with world := (localWorld before.world, result.2.1) }
      platform := result.2.2
      inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight })) <$>
    ((frontend hide setup.source view failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential)
      helper writer hmac before handle application).run before.front).run (before.world.world.2, before.platform)

end Concrete

/-- Known mode always completes with the concrete entry. -/
theorem choiceOf_none (output : Output) : choiceOf (n := n) none output = .known output := rfl

theorem pin_run (current : session.ServerAuthenticationPin) (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (pin (n := n) current).run before = pure (.ok (.Some current), before) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.M

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin_run
