-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet
/-! World-external counterparts of the root-free quiet callbacks of the later-disclosure entry layer.

`EntryCallbacksQuiet.coreQuiet` runs every low callback other than Accept, Build and Finish on the five quiet coordinates (`EntryCallbacksQuiet.Core`: Local World, Beacon owners, parsed-Accept counter, platform, KEM provider) and interprets its World leaves on the record World coordinate, followed by the native uniform-accounting mask. This module gives the same callbacks typed `StateT Core (OracleComp (EnvEffects n))`: the World leaf `worldCore` is the EnvEffects query itself (no local World, no mask); the Server-role primitive, KEM provider and platform writer leaves are the World-free entry leaves with EnvEffects coins; the Beacon frontend wrapper `coreBlock` runs the monad-generic frontend programs (Beacon creation, Init bundle) on the owners and the erased Local World exactly as the entry wrapper, and re-joins the journal at the kept record World coordinate.

The record sends (`serverSend`, `serverRaw`, `beaconSend`, `beaconRaw` and the trusted refused oversized sends) are not environment commands: the native dispatch `PqxdhRecordLiftInterface.native` sends them straight to the World, so the environment never runs them. Their entries here are the refusal replies of the entry callbacks' missing-owner branch and touch no state; they exist only to make the low family total. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- Mirror of `EntryCallbacksQuiet.entryZoom` (`C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.lean:55`): a quiet-coordinate program inside the entry state; frontend, entry table and in-flight keys are untouched. -/
def entryZoom {α : Type} (work : StateT (Core n mlSource KemSK P) (Env n) α) : StateT (State n mlSource KemSK P) (Env n) α := fun e =>
  (fun result => (result.1, entryPut e result.2)) <$> work.run (entryCore e)

/-- Mirror of the World effect leaf `EntryCallbacksQuiet.worldCore` (`…EntryCallbacksQuiet.lean:187`): the EnvEffects query itself. -/
def worldCore (query : (EnvEffects n).Domain) : StateT (Core n mlSource KemSK P) (Env n) ((EnvEffects n).Range query) :=
  StateT.lift ((EnvEffects n).query query)

/-- Mirror of the Beacon frontend wrapper `EntryCallbacksQuiet.coreBlock` (`…EntryCallbacksQuiet.lean:257`): the frontend program on the owners and the erased Local World under the leaf handler; owners and journal are written back at the kept record World coordinate. -/
noncomputable def coreBlock {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    StateT (Core n mlSource KemSK P) (Env n) R := fun c => do
  let result ← (simulateQ handler ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world))).run c
  pure (finish result.1.1.1, { result.2 with
    beacons := result.1.1.2
    world := RegistrationWorldAgreementCompiler.join result.1.2 (localWorld result.2.world) })

/-- The zero shared secret of the unreachable encapsulation stub (as `EntryCallbacksQuiet`). -/
def zeroSecret : MlKemSharedSecret := List.Vector.replicate 32 0

/-- The zero ciphertext of the unreachable encapsulation stub (as `EntryCallbacksQuiet`). -/
def zeroCiphertext : MlKem768Ciphertext := List.Vector.replicate 1088 0

section Concrete
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Mirror of `EntryCallbacksQuiet.primitiveCore` (`…EntryCallbacksQuiet.lean:273`): the Server-role primitive leaf on the role-backend auxiliary with EnvEffects coins, without the World mask. -/
noncomputable def primitiveCore (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    StateT (Core n mlSource KemSK P) (Env n) (RegistrationNativeKemInterface.OtherSpec.Range query) := fun c =>
  (fun result => (result.1, { c with world := { c.world with auxiliary := result.2 } })) <$>
    coins ((RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run c.world.auxiliary)

/-- Mirror of `EntryCallbacksQuiet.trustedCore` (`…EntryCallbacksQuiet.lean:285`): World leaves as EnvEffects queries, the Server-role primitive, the early KEM provider (`EntryCallbacksQuiet.providerCore` with EnvEffects coins) and the same unreachable decapsulation/encapsulation stubs. -/
noncomputable def trustedCore : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT (Core n mlSource KemSK P) (Env n))
  | .inl query => worldCore query
  | .inr (.inl query) => primitiveCore setup checks representation created query
  | .inr (.inr (.inl .create)) => liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore
      setup selected pairs publicKey challenge (.inr (.inl .create)))
  | .inr (.inr (.inl (.reveal handle))) => liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore
      setup selected pairs publicKey challenge (.inr (.inl (.reveal handle))))
  | .inr (.inr (.inl (.decapsulate _ _))) => pure none
  | .inr (.inr (.inr _)) => pure (zeroCiphertext, zeroSecret)

variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Mirror of `EntryCallbacksQuiet.writerCore` (`…EntryCallbacksQuiet.lean:304`): the platform writer leaf with EnvEffects coins. -/
noncomputable def writerCore (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) :
    StateT (Core n mlSource KemSK P) (Env n) ((AdapterRegistrationWriterRequestMonad.Spec E).Range query) := fun c =>
  (fun result => (result.1, { c with platform := result.2 })) <$> coins ((writer query).run c.platform)

/-- Mirror of the Init bundle leaf interpreter `EntryCallbacksQuiet.bundleCore` (`…EntryCallbacksQuiet.lean:525`). -/
noncomputable def bundleCore : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK) (StateT (Core n mlSource KemSK P) (Env n))
  | .inl query => trustedCore setup checks representation created selected pairs publicKey challenge query
  | .inr query => writerCore writer query

/-- Mirror of `EntryCallbacksQuiet.coreQuiet` (`…EntryCallbacksQuiet.lean:628`) with the actual raw parsing; record sends (not environment commands) answer the refusal reply. -/
noncomputable def coreQuiet : (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) → QuietQuery query →
    StateT (Core n mlSource KemSK P) (Env n) (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
  | .inl (.inl coin), _ => worldCore (.inl coin)
  | .inl (.inr (.create edPin mlPin keyId)), _ =>
      match PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin),
        RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
      | some edPin, some mlPin => RegistrationNativeRawAdapter.resultOption <$>
          coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge)
            (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id
      | _, _ => pure none
  | .inl (.inr (.bundle owner)), _ => RegistrationNativeRawAdapter.resultOption <$>
      coreBlock (bundleCore setup checks representation created selected pairs publicKey challenge writer)
        (RegistrationNativePlatformGenericBundle.program E setup mlSource owner)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))
  | .inl (.inr (.accept _)), rootFree => False.elim rootFree
  | .inl (.inr (.build _ _)), rootFree => False.elim rootFree
  | .inl (.inr (.finish _ _)), rootFree => False.elim rootFree
  | .inl (.inr (.hmac key message)), _ => pure (setup.hmac.eval key message)
  | .inl (.inr (.hash bytes)), _ => worldCore (.inr (.hash bytes))
  | .inl (.inr (.serverSend _ _)), _ => pure none
  | .inl (.inr (.serverRaw _)), _ => pure .None
  | .inl (.inr (.beaconSend _ _)), _ => pure none
  | .inl (.inr (.beaconRaw _ _)), _ => pure .None
  | .inr (.serverSend _ _ _), _ => pure none
  | .inr (.beaconSend _ _ _), _ => pure none

/-- Mirror of `EntryCallbacksQuiet.quietLocal`/`quiet` (`…EntryCallbacksQuiet.lean:658-663`): `coreQuiet` on the quiet coordinates of the entry state. -/
noncomputable def quiet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query) :
    StateT (State n mlSource KemSK P) (Env n) (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  entryZoom (coreQuiet setup checks representation created selected pairs publicKey challenge writer query rootFree)

end Concrete

theorem entryZoom_run {α : Type} (work : StateT (Core n mlSource KemSK P) (Env n) α) (e : State n mlSource KemSK P) :
    (entryZoom work).run e = (fun result => (result.1, entryPut e result.2)) <$> work.run (entryCore e) := rfl

theorem worldCore_run (query : (EnvEffects n).Domain) (c : Core n mlSource KemSK P) :
    (worldCore query).run c = (((EnvEffects n).query query : Env n _) >>= fun reply => pure (reply, c)) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroSecret' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroSecret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroCiphertext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroCiphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run
