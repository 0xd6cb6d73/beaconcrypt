-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryOwnerInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformCoherenceRun
/-! Complete current ordinary source callbacks retain generated recipient ownership, the stored scalar/public-prekey equation and each pending controller's actual Server binding. Literal dynamic record routing preserves the whole native owner table and KEM pool, while lifecycle/source-writer paths use their existing exact local contracts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {E P I KemSK A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

def Holds (setup : Setup base KemSK) (state : Native) : Prop :=
  RegistrationNativePlatformOwnerInvariants.Holds setup state ∧ RegistrationNativeBeaconCoherence.Holds state.beacons

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (reserveRegistration reservePeer : StateT P ProbComp Bool)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "actual" => RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

/-- Every actual current typed callback preserves all three source invariants, including dynamic ordinary records and every failed lifecycle suffix. -/
theorem query (q : RegistrationNativeRawAdapter.TypedSpec.Domain) (before after : Native) (previous next : P)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range q) (prior : Holds setup before)
    (supported : ((reply, after), next) ∈ support (((actual q).run before).run previous)) : Holds setup after := by
  have owners := RegistrationNativePlatformOrdinaryOwnerInvariants.handler setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer q before after previous next reply prior.1 supported
  have ordinary (same : actual q = RegistrationNativePlatformExperiment.handler coins setup checks canonical route representation created source credential
      view failure allocation reserveRegistration reservePeer erased helper writer q) : RegistrationNativeBeaconCoherence.Holds after.beacons := by
    rw [same] at supported
    exact RegistrationNativePlatformCoherenceRun.handler coins setup checks canonical route representation created credential view failure allocation
      reserveRegistration reservePeer erased helper writer q before after previous next reply prior.2 supported
  have routed (query : PqxdhRecordLiftInterface.RecordQuery) (answer : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
      (called : ((answer, after), next) ∈ support (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserveFrame route query source).run before).run previous)) :
      RegistrationNativeBeaconCoherence.Holds after.beacons := by
    have fields := RegistrationNativePlatformOrdinaryTokenFrames.record setup wire reserveFrame route query before after previous next answer called
    have ownerTable : after.beacons = before.beacons := congrArg (fun value => value.2.2) fields
    simpa only [ownerTable] using prior.2
  refine ⟨owners, ?_⟩
  cases q with
  | inl coin => exact ordinary rfl
  | inr command => cases command with
    | serverSend keyId plaintext => exact routed (.inl (.inl (plaintext, keyId))) _ supported
    | serverRaw raw => exact routed (.inl (.inr raw)) _ supported
    | beaconSend owner plaintext => exact routed (.inr (owner, .inl plaintext)) _ supported
    | beaconRaw owner raw => exact routed (.inr (owner, .inr raw)) _ supported
    | _ => exact ordinary rfl

/-- Arbitrary complete current source work retains these source invariants and every native/platform poststate. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before after : Native) (previous next : P) (reply : A)
    (prior : Holds setup before)
    (supported : ((reply, after), next) ∈ support (((simulateQ actual work).run before).run previous)) : Holds setup after := by
  induction work using OracleComp.inductionOn generalizing before after previous next with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
    exact supported.1.2 ▸ prior
  | query_bind q continuation ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨value, middle⟩, platform⟩, called, continued⟩ := supported
    exact ih value middle after platform next
      (query setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        q before middle previous platform value prior called) continued

/-- Actual original native startup discharges all three starting invariants internally for the complete current source continuation. -/
theorem initialized (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (identifier : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier))
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (after : Native) (previous next : P) (reply : A)
    (supported : ((reply, after), next) ∈ support (((simulateQ
      (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation initial.created source initial.credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run initial.state).run previous)) : Holds setup after :=
  program setup checks wire route representation initial.created initial.credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    work initial.state after previous next reply
    ⟨⟨RegistrationNativeKemBirthRun.start_holds setup source ensureInit identityIndex identifier initial started,
      RegistrationNativePrekeyCoherence.start setup ensureInit identityIndex identifier initial started⟩,
      RegistrationNativeBeaconCoherenceRun.start_holds setup source ensureInit identityIndex identifier initial started⟩ supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized
