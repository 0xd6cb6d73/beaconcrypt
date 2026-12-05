-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocalQuiet
/-! Route A' A'2a of the archival later-disclosure middle hop: per-leaf commutation of the World-free, stored-pin, capability, KEM-provider and entry leaves.

The uniform-entry archival experiment runs the later-disclosure entry callbacks (`LaterDisclosureEntryCallbacks.family`, the Codex side) on an entry state that contains the record World, with its 108-byte key-schedule entries answered by VCVio's lazy uniform table. The World client of the route A' environment runs their World-external mirror (`LaterDisclosureWorldInterpreter.family`, the joint side) on an entry state whose record World coordinate is a placeholder, with every World operation sent to the shared record World. Both families are built from leaf handlers over the same callback programs (contract C-W of A-FA-12), so their comparison splits into one obligation per leaf.

For a joint leaf computation `j` and the corresponding Codex leaf computation `c`, `Step j c` (`LaterDisclosureWorldCommuteLocalCore`) states: commutation (from every joint state, the analysis view `maskJ` of the Codex image `joint` of the joint outcome is the analysis view of the Codex outcome from the Codex image of the joint state), Codex input congruence (the masked Codex outcome depends only on the masked input) and placement (the joint leaf never writes the record World coordinate). `maskJ` forgets only private accounting: the record World's uniform-draw counter, native call map and EnvEffects coin-effect ledger, and the write-only record-request journal. This module collects the leaf families proved in the helper modules for the concrete handlers of the two families:

* `accept_local`: every leaf of the Accept handler except Init authentication (presence leaf with atom hit, atom miss, literal and refusal; Server agreement leaves: native conversion, generation, DH, the early KEM provider for pool and encapsulation queries, literal encapsulation; replay-aware retention; the Current side requests view, tick, pure stored pin and platform reservation);
* `finish_local`: every presence and Beacon agreement leaf of the Finish handler (owner-local conversion, generation, DH and decapsulation inputs with World coins, the early KEM provider, literal encapsulation);
* the quiet leaves (`LaterDisclosureWorldCommuteLocalQuiet`): every World effect leaf (coins, public hash, owner and installation capabilities), the Server-role primitive, KEM provider and platform writer leaves, and the Beacon create and Init bundle leaf interpreters, plus the single-leaf low callbacks coin, public HMAC and public hash;
* the World-neutral read (unconditional) and write (when it keeps the entry table), and the get/put laws of the neutral requests on both flattened sides (`family_laws`, `stackA_laws`).

`query_commute`, `codex_input` and `query_placed` restate a leaf step on the environment state of the World client (`LaterDisclosureWorldInterpreter.zoom`). Program-level composition is `simulate_step` (`LaterDisclosureWorldCommuteLocalCore`); the flattened simulations are the flattening of the nested ones (`codexRun_simulate`, `jointRun_simulate`). No probability bound, cryptographic assumption or execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env EA Placed zoom embedN GetPutLaws)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-! ## Environment-state form -/

/-- Commutation of a leaf step on the environment state of the World client. -/
theorem query_commute {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (step : Step j c) (s : JointA n mlSource KemSK P) :
    Prod.map id (maskJ ∘ jointA) <$> (jointRunA (zoom j)).run s = Prod.map id maskJ <$> (codexRun c).run (jointA s) :=
  commutes_zoom j c step.commutes s

/-- Codex input congruence of a leaf step (for every Codex state, no premise). -/
theorem codex_input {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (step : Step j c) (x : State n mlSource KemSK P × EntryCache) :
    Prod.map id maskJ <$> (codexRun c).run (maskJ x) = Prod.map id maskJ <$> (codexRun c).run x :=
  step.input x

/-- Placement of a leaf step on the environment state of the World client. -/
theorem query_placed {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (step : Step j c) (s : JointA n mlSource KemSK P)
    (placed : Placed s.1) : ∀ r ∈ support ((jointRunA (zoom j)).run s), Placed r.2.1 :=
  placed_zoom j step.placed s placed

/-! ## The concrete Accept and Finish handlers -/

section Handlers
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (exposed : Bool)

/-- Every leaf of the Accept handler of the two families except Init authentication: presence (atom hit and miss, literal, refusal), Server agreement (native primitives, early KEM provider, literal encapsulation), replay-aware retention, and the Current side requests view, tick, pure stored pin and reservation. -/
theorem accept_local (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec).Domain) (isLocal : AcceptLocal query) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler (n := n) (mlSource := mlSource)
        setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup.source.crypto mlSource.verify reserveRegistration query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
        mlSource.verify reserveRegistration query) :=
  acceptHandler_step setup _ route mlSource.verify setup.source.crypto reserveRegistration setup.source setup.hmac _
    (agreementTail_free setup checks representation created.seed selected pairs publicKey challenge exposed) query isLocal

/-- Every presence and Beacon agreement leaf of the Finish handler of the two families, for every Beacon owner and one-time key, every slot choice, wire, owner index and response packet. -/
theorem finish_local (hide : State n mlSource KemSK P → Key → Option (Slot n)) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler (P := P) hide setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed) setup wire index packet (.inr (owner, oneTime, .inl query)))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
          exposed) setup wire index packet (.inr (owner, oneTime, .inl query))) :=
  finishDriver_step setup selected pairs publicKey challenge exposed owner oneTime setup.hmac query

end Handlers

/-! ## Get/put laws of the two families -/

section Laws
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The World-neutral requests over the Codex callback family satisfy the get/put laws on the flattened Codex state (entry state and lazy entry cache). -/
theorem family_laws (exposed : Bool) :
    GetPutLaws (fun query => codexOf (embedN (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
      reserveRegistration reservePeer erased helper exposed)) (.inl query)) Prod.fst (fun x e => (e, x.2)) id :=
  codex_laws _

/-- The World-neutral requests over the World-external family, zoomed onto the environment state, satisfy the get/put laws on the flattened joint state (environment state and shared World), for both the known and the hidden client. -/
theorem stackA_laws (hidden exposed : Bool) :
    GetPutLaws (fun query => jointOfA (fun query => zoom (embedN (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      (n := n) setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
      reserveRegistration reservePeer erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
      exposed) query)) (.inl query)) (·.1.entry) (fun s e => ({ s.1 with entry := e }, s.2)) id :=
  jointA_laws _

end Laws

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_local includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreementTail_free, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.retained_free, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.side_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_commutes, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_mask, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_miss]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_local includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coin_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_coins, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_coins, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tail_lift_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_input]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hash_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietWorld_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_input]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.query_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.query_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codex_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codex_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.query_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.query_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.family_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.family_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.stackA_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.stackA_laws
