-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLowSource
/-! Initial-payload client metadata captures the actual masked opening and observed roots before the selected Build. It keeps the original two-alternative transcript and separate source ordinal. The indexed callback returns its ordinary reply while private root observations update only the client's state. -/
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

/-- The private opening of the challenged Build uses only values available to the actual indexed client. -/
structure Dispatch (n : Nat) (source : RegistrationNativeMldsa.Source) where
  session : Nat
  left : Slice U8
  right : Slice U8
  bit : Bool
  opening : RegistrationNativeKemServerState.State n source
  roots : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.ClientRoots
  publicBefore : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  apiPosition : Nat
  sourceOrdinal : Nat

/-- Initial challenge metadata is distinct from the ordinary record ledger and contains no private source tape. -/
structure ClientState (n : Nat) (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  lower : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
  selected : Option (Dispatch n source)
  transcript : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry
  application : List (Nat × Option Pqxdh.Bytes)
  sourceOrdinal : Nat

/-- A completed selected callback retains the pre-Build opening even when its public reply is absent. -/
noncomputable def afterSelected (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : RegistrationNativeKemServerState.State n source)
    (before : ClientState n source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) : ClientState n source KemSK :=
  { before with
    lower := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow none
      (.inl (.inr (.build session (some (if bit then right else left))))) reply observed opening before.lower
    selected := some ⟨session, left, right, bit, opening, before.lower.roots, before.transcript,
      before.lower.history.position, before.sourceOrdinal⟩
    sourceOrdinal := before.sourceOrdinal + 1 }

/-- The exact selected payload reaches one observed indexed Build after its actual opening getter. -/
noncomputable def clientSelectedBuild (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT (ClientState n source KemSK) (OracleComp Template)
      (Option PqxdhServerRegistrationPublication.Response) := fun before => do
  let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
  let called ← (Template).query (.inl (.inl (opening.parsedAccepts,
    .inl (.inr (.build session (some (if bit then right else left)))))))
  pure (called.1, afterSelected bit session left right opening before called.1 called.2)

/-- Getter state is threaded into the real callback; no getter-preserves-state equation is assumed. -/
theorem client_selected_run {S : Type} (implementation : QueryImpl Template (StateT S ProbComp))
    (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : ClientState n source KemSK) (backend : S) :
    (simulateQ implementation ((clientSelectedBuild bit session left right).run before)).run backend = (do
      let opening ← (implementation (.inl (.inr (.inl ())))).run backend
      let called ← (implementation (.inl (.inl (opening.1.parsedAccepts,
        .inl (.inr (.build session (some (if bit then right else left)))))))).run opening.2
      pure ((called.1.1, afterSelected bit session left right opening.1 before called.1.1 called.1.2), called.2)) := by
  simp only [clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  rfl

/-- The captured clock is the opening API/source position, while the completed source callback advances only the live source count. -/
theorem selected_receipt (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (afterSelected bit session left right opening before reply observed).selected =
      some ⟨session, left, right, bit, opening, before.lower.roots, before.transcript,
        before.lower.history.position, before.sourceOrdinal⟩ ∧
    (afterSelected bit session left right opening before reply observed).sourceOrdinal = before.sourceOrdinal + 1 :=
  ⟨rfl, rfl⟩

/-- An absent Build response retains the same private dispatch selector rather than erasing eligibility inputs. -/
theorem selected_missing_reply (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (afterSelected bit session left right opening before none observed).selected.isSome = true := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Dispatch
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_receipt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_missing_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_missing_reply

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]
