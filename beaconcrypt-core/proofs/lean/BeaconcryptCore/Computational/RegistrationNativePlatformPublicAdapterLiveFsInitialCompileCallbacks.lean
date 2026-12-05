-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringStart
/-! The concrete initial-payload client forwards actual observed callbacks, keeps application results private, and returns the original success-bit projections. Initial challenge attempts retain both alternatives and refused entries, independently of source callback count. Current reads use the actual masked client and pool service with an explicit sticky stop policy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
local notation "Template" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

/-- Original empty initial metadata surrounds the accepted empty lower client. -/
def ClientState.initial : ClientState n source KemSK :=
  ⟨RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial, none, [], [], 0⟩

/-- The initial policy reads the original initial transcript rather than a canonical ordinary-record ledger. -/
abbrev Policy (n : Nat) (source : RegistrationNativeMldsa.Source) :=
  List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry →
    RegistrationNativeKemServerState.State n source → RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Bool

/-- Every original application result remains private before the network reply projection. -/
def afterOrdinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (before : ClientState n source KemSK) : ClientState n source KemSK :=
  { before with
    transcript := before.transcript ++ [⟨.inl query, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual⟩]
    application := before.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply query actual }

/-- One ordinary callback preserves None versus Some input and returns exactly the original private-application projection. -/
noncomputable def clientOrdinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) :
    StateT (ClientState n source KemSK) (OracleComp Template)
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query) := fun before => do
  let result ← (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl query)).run before.lower
  pure (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
    afterOrdinary query result.1 { before with lower := result.2, sourceOrdinal := before.sourceOrdinal + 1 })

/-- The original two-alternative challenge receipt is appended after the actual selected callback. -/
def afterChallenge (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response) (before : ClientState n source KemSK) : ClientState n source KemSK :=
  { before with transcript := before.transcript ++
    [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply] }

/-- A refused challenge records its public attempt and one API tick while preserving the source ordinal and selected opening. -/
def refuseChallenge (session : Nat) (left right : Slice U8) (before : ClientState n source KemSK) : ClientState n source KemSK :=
  afterChallenge session left right none
    { before with lower := { before.lower with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.tick before.lower.history } }

/-- Admission uses the original single selected-dispatch and equal nonempty alternatives rule. -/
noncomputable def clientChallenge (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT (ClientState n source KemSK) (OracleComp Template)
      (Option PqxdhServerRegistrationPublication.Response) := fun before =>
  if !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then do
    let result ← (clientSelectedBuild bit session left right).run before
    pure (result.1, afterChallenge session left right result.1 result.2)
  else pure (none, refuseChallenge session left right before)

/-- Read replies and the sticky flag use the existing actual current-field and private pool service. -/
noncomputable def clientRead (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    StateT (ClientState n source KemSK) (OracleComp Template)
      (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)) := fun before => do
  let result ← (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential
    (fun _ opening asked => policy before.transcript opening asked) refused request).run before.lower
  pure (result.1, { before with lower := result.2 })

/-- The complete actual initial/read interface is a concrete observed indexed client for each hidden bit. -/
noncomputable def clientHandler (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat) (bit : Bool) :
    QueryImpl Combined (StateT (ClientState n source KemSK) (OracleComp Template))
  | .inl (.inl query) => clientOrdinary query
  | .inl (.inr (.build session left right)) => clientChallenge bit session left right
  | .inr request => clientRead created credential policy refused request

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler
