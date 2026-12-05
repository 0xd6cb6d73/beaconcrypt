-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame
import BeaconcryptCore.Computational.RegistrationNativeLorCoverage
import BeaconcryptCore.Computational.RegistrationNativeCanonicalCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
/-! Final events of the archival later-disclosure endpoint of the public adapter. The game is the actual initialized current-source archival run `RegistrationNativePlatformPublicAdapterArchivalIndexedGame.sourceGame` in mode P at World size `budget.cap 4 + budget.cap 5`: the same startup sample, logged dispatcher and ledger work as the ordinary public-adapter profile, then the normalized classical archive (Ed25519 identity seeds and X25519 Beacon prekey, one-time and Server ephemeral scalars), then an adaptive post client over coins, public HMAC and the shared BLAKE2b cache.

Each final event reads the pair (first-phase value, post output) together with the ledger, as fixed by the endpoint conventions (rule A2). `lift` turns such an event into a game decision: a first phase that ends in Rust failure or divergence gives `false` for winning and eligibility alike (rules F2 and F4); the post output cannot rescue a failed run. `lorBroad`/`lorShare` are the unchanged broad LR event and its canonical per-target share, and `appBroad`/`appShare` are the APP claim event and its per-target winning/selector events, all over the target type `TargetCoordinates.Target budget`. `book₀` is the empty root book used by the prefix comparison. Nothing here states a security property. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)

/-- The empty root book (empty correlated Extract family, no touches, no reads), the initial book of the archival post accounting. -/
def book₀ : RegistrationNativePlatformPublicAdapterArchivalRootService.State :=
  ((⟨PqxdhJointDhExtractFamily.empty, []⟩ : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book), [])

/-- A final event over (first-phase value, post output) and the ledger, read on the archival outcome. Rust failure or divergence of the first phase gives `false`. -/
def lift {Value Out : Type} (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (_publication : RegistrationNativeExperiment.Public) (result : RustM (Value × RegistrationNativeLedger.State))
    (output : Out) : Bool :=
  match result with
  | .ok value => event ((value.1, output), value.2)
  | .fail _ => false
  | .div => false

theorem lift_ok {Value Out : Type} (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (publication : RegistrationNativeExperiment.Public) (value : Value) (ledger : RegistrationNativeLedger.State)
    (output : Out) : lift event publication (.ok (value, ledger)) output = event ((value, output), ledger) := rfl

theorem lift_fail {Value Out : Type} (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (publication : RegistrationNativeExperiment.Public) (error : Aeneas.Std.Error) (output : Out) :
    lift event publication (.fail error : RustM (Value × RegistrationNativeLedger.State)) output = false := rfl

theorem lift_div {Value Out : Type} (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (publication : RegistrationNativeExperiment.Public) (output : Out) :
    lift event publication (.div : RustM (Value × RegistrationNativeLedger.State)) output = false := rfl

variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire

/-- The actual initialized current-source archival game in mode P, read through an arbitrary first-result and post-output decision. -/
noncomputable def game
    (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool) :
    ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.sourceGame (n := budget.cap 4 + budget.cap 5) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second decision identityIndex serverKeyId previous rng

/-- The event game is literally the archival execution `ArchivalExecution.game` (startup, actual first phase, archive, post client) projected to its decision. -/
theorem game_source
    (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool) :
    game configuration identityIndex serverKeyId rng bounds first second budget previous decision =
      Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalExecution.game (n := budget.cap 4 + budget.cap 5) configuration
        identityIndex serverKeyId rng bounds PqxdhDeploymentInterface.Mode.P first second
        (fun publication output result _ => decision publication (Prod.fst <$> output.1) result)).run previous := rfl

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)

/-- The unchanged broad LR event (`winning = true`: win, `false`: eligibility), read on (first value, post output) of the actual archival run. -/
noncomputable def lorBroad (winning : Bool) : ProbComp Bool :=
  game configuration identityIndex serverKeyId rng bounds first second budget previous
    (lift (RegistrationNativeLorCoverage.broad setup.source.crypto canonical serverKeyId budget filter guess winning))

/-- The canonical share of the same LR event at one target. -/
noncomputable def lorShare (target : Target budget) (winning : Bool) : ProbComp Bool :=
  game configuration identityIndex serverKeyId rng bounds first second budget previous
    (lift (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target winning))
end Lor

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))

/-- The APP claim event (the claimed bytes equal a fresh message of a designated session), read on (first value, post output). -/
noncomputable def appBroad : ProbComp Bool :=
  game configuration identityIndex serverKeyId rng bounds first second budget previous
    (lift fun result => RegistrationNativeEvents.ceAppEvent setup.source.crypto canonical serverKeyId budget claim
      (result.1, (result.2, ())))

/-- The per-target APP events: the winning claim at the target (`winning = true`) and the target selector (`winning = false`). -/
noncomputable def appShare (target : Target budget) (winning : Bool) : ProbComp Bool :=
  game configuration identityIndex serverKeyId rng bounds first second budget previous
    (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2))
end App

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.book₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.book₀

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_ok

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_fail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift_div

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare
