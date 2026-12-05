-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService

/-! Bridge from the cell service of `LiveFsCellService` to the proved initializer hop of `LiveFsInitialCore`.

`LiveFsInitialCore` states the initializer hop for the cell interface without the root reveal. `toCore` forwards every cell request and every other oracle request of a client unchanged and answers root reveals as stopped. When some stop threshold is positive the root reveal of `LiveFsCellService.impl` is stopped, so the service with its other oracles is the `LiveFsInitialCore` service run on the forwarded client (`run_core`), and the game of `LiveFsCellService` is the `LiveFsInitialCore` game of the forwarded client for every world sampler (`game_core`). `LiveFsInitialCore.init_core` therefore bounds the initializer hop of this service at every stop with a positive threshold, with its candidate-count premise stated for the same runs. At the all-zero stop the root is revealed and no such bound can hold, which is why the positive-threshold premise is needed. -/

open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Reply chainAt cellAt lineageImpl)

namespace CellService

/-! ### Bridge to the initializer hop and the generic join lift -/

section Bridge
variable {ι : Type} {Other : OracleSpec ι}

/-- The client over the cell interface of `LiveFsInitialCore`: every request is forwarded, root reveals are answered as stopped. -/
def toCore : QueryImpl (Spec + Other)
    (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other))
  | .inl (.known address) =>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inl (.known address))
  | .inl (.step d i) =>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inl (.step d i))
  | .inl (.reveal d i) =>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inl (.reveal d i))
  | .inl .revealRoot => pure .stopped
  | .inr t => (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inr t)

private theorem forward_inl (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (q : RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other) (liftM ((RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inl q))) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop q := by
  rw [simulateQ_spec_query, QueryImpl.add_apply_inl]

private theorem forward_inr (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (t : ι) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other) (liftM ((RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other).query (.inr t))) = other t := by
  rw [simulateQ_spec_query, QueryImpl.add_apply_inr]

private theorem core_pure (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (x : Reply) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other) (pure x : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other) Reply) = pure x :=
  simulateQ_pure _ _

/-- When some threshold is positive, this service with its other oracles is the `LiveFsInitialCore` service run on the forwarded client. -/
theorem run_core (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (positive : ∃ d, stop d ≠ 0) (other : QueryImpl Other ProbComp) {Result : Type}
    (work : OracleComp (Spec + Other) Result) :
    simulateQ (impl source world stop + other) work =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other)
        (simulateQ toCore work) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with (address | ⟨d, i⟩ | ⟨d, i⟩ | _) | t
  · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inl]
    exact (forward_inl source world stop other (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query.known address)).symm
  · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inl]
    exact (forward_inl source world stop other (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query.step d i)).symm
  · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inl]
    exact (forward_inl source world stop other (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query.reveal d i)).symm
  · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inl]
    refine Eq.trans ?_ (core_pure source world stop other Reply.stopped).symm
    exact revealRoot_stopped source world stop positive
  · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inr]
    exact (forward_inr source world stop other t).symm

/-- When some threshold is positive, the game of this service is the `LiveFsInitialCore` game of the forwarded client, for every world sampler; so `LiveFsInitialCore.init_core` bounds the initializer hop of this service. -/
theorem game_core (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp World) (other : QueryImpl Other ProbComp)
    {Result : Type} (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (positive : ∃ d, stop d ≠ 0)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    game source sample other work stop ok span cands =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.game source sample other (simulateQ toCore work)
        stop ok span cands := by
  simp only [game, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.game,
    run_core source _ stop positive other work]

end Bridge

end CellService

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.toCore' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.toCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.run_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.run_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game_core
