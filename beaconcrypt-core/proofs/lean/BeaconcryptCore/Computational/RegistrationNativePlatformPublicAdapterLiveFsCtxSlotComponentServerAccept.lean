-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerHandler

/-! Literal typed Accept runs its complete original Current AST exactly once and returns the ordered per-call root observations beside the original SDK reply. Concrete callbacks supply every source and reached-prefix fact internally, retaining the complete native marginal and the full changing combined state in their respective conclusions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- The literal original typed Accept AST keeps both replay checks, authentication events, stateful reservation, agreement and one-use retention in their original order and with every returned Rust outcome. -/
noncomputable def observed (rootIndex : Nat) (packet : registration.InitPacket) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) (RustM (Option Nat)) :=
  simulateQ (acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- Complete observed Accept restores its original SDK reply, ordered observations and complete native Word marginal, with all actual callbacks and reached-prefix facts supplied internally. -/
theorem observed_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((observed setup checks representation seed selected pairs publicKey challenge exposed
            reserveRegistration rootIndex packet).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH setup checks representation seed selected
          pairs publicKey challenge exposed reserveRegistration rootIndex packet).run
            (before.1, projectState key ctx.2.cache before.2)) :=
  accept_program_source setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    decode ctxCrypto key crypto world stop direction ordinal rootIndex
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before ctx held

attribute [local irreducible] observed acceptHandler RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Every supported complete observed Accept derives its full reached combined prefix through the actual controller, without a caller syntax, callback, success or poststate certificate. -/
theorem observed_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : ((RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((observed setup checks representation seed selected pairs publicKey challenge exposed
          reserveRegistration rootIndex packet).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  have reached := supported
  simp only [observed] at reached
  exact accept_program_prefix setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    decode ctxCrypto key crypto world stop direction ordinal rootIndex
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before ctx held result reached

/-- One actual Accept initializes only the per-call observation list, executes typed Accept once and returns its SDK reply followed by the complete ordered root observations. -/
noncomputable def accept (rootIndex : Nat) (packet : registration.InitPacket) :
    ServiceM n source P KemSK (RustM (Option Nat) × List (Option CellService.Handle)) := fun before =>
  (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
      rootIndex packet).run ([], before)

/-- Exact Accept execution retains the entire reached Word and merely returns the original per-call observations alongside the SDK reply. -/
theorem accept_run (rootIndex : Nat) (packet : registration.InitPacket) (before : State n source P KemSK) :
    (accept setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
          rootIndex packet).run ([], before) := rfl

/-- Actual complete Accept preserves its full combined prefix on every supported result, deriving all intermediate conditions from the unchanged original controller internally. -/
theorem accept_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (packet : registration.InitPacket)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((accept setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
          rootIndex packet).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [accept_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact observed_prefix setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    decode ctxCrypto key crypto world stop direction ordinal rootIndex packet ([], before) ctx held actual reached

/-- The complete actual Accept restores the original reply, ordered observations and entire native Word marginal with only incoming local Prefix and no caller body, authentication, source or poststate certificate. -/
theorem accept_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (packet : registration.InitPacket)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((accept setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
            rootIndex packet).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptH setup checks representation seed selected pairs
          publicKey challenge exposed reserveRegistration rootIndex packet).run (projectState key ctx.2.cache before)) := by
  have law := congrArg (fun actual => (fun result => ((result.1, result.2.1), result.2.2)) <$> actual)
    (observed_source setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
      decode ctxCrypto key crypto world stop direction ordinal rootIndex packet ([], before) ctx held)
  simp only [Functor.map_map] at law
  rw [accept_run]
  change _ = simulateQ (CellService.impl crypto world stop + CellService.coins)
    ((fun result => ((result.1, result.2.1), result.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH setup checks representation seed selected pairs
        publicKey challenge exposed reserveRegistration rootIndex packet).run ([], projectState key ctx.2.cache before))
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using law

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_prefix,
  OracleComp.mem_support_map_peel]
