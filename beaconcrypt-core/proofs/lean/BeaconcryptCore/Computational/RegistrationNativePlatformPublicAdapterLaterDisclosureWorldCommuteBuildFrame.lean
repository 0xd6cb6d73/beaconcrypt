-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend
/-! Relational transport through the one-use root-reference Build frontend (A-FA-16d, generic part).

The Server Build of the later-disclosure entry layer and of its World-external mirror are two instances of the same monad-generic program, `ArchivalRootReferenceFrontend.build` (`C/RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.lean:42`), with different monads and different leaves (AD transcript hash, stored-pin read, peer reservation, occupancy check and completion service). This module proves, once and for all, that the frontend transports any relation between computations of two monads that is closed under `pure` and `bind` (`Relational`): if the five leaves of the two instances are pairwise related, so are the two complete frontends, on every handle, application and frontend state. The same holds for every stage of the frontend (the owned AD-hash resume `derive`, the occupancy continuation `afterOccupancy`, the pin continuation `afterPin`, the stage `complete`, the control commit `finished` and the frontend `complete`), so no branch of the protocol order (take, application gate, stored pin, completion lookup, preflight, occupancy, AD hash, reservation, completion, commit) is skipped. A relation on the frontend's base monads is lifted to the frontend-state transformer by `Lift`, which is again relational (`lift_relational`). No probability, state or protocol fact is used: everything is structural. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup (Lookup)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply Finish)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (Service)

section Generic
variable {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]

/-- A relation between computations of two monads that is closed under `pure` (with the same value) and under `bind` (with pointwise related continuations). -/
structure Relational (R : ∀ α : Type, m₁ α → m₂ α → Prop) : Prop where
  pure : ∀ {α : Type} (value : α), R α (Pure.pure value) (Pure.pure value)
  bind : ∀ {α β : Type} (x₁ : m₁ α) (x₂ : m₂ α) (k₁ : α → m₁ β) (k₂ : α → m₂ β),
    R α x₁ x₂ → (∀ value, R β (k₁ value) (k₂ value)) → R β (x₁ >>= k₁) (x₂ >>= k₂)

/-- A relation on base computations lifted to state transformers over the same state: related from every state. -/
def Lift (σ : Type) (R : ∀ α : Type, m₁ α → m₂ α → Prop) (α : Type) (y₁ : StateT σ m₁ α) (y₂ : StateT σ m₂ α) : Prop :=
  ∀ s, R (α × σ) (y₁.run s) (y₂.run s)

/-- The lifted relation is again relational. -/
theorem lift_relational {σ : Type} {R : ∀ α : Type, m₁ α → m₂ α → Prop} (hR : Relational R) :
    Relational (Lift σ R) where
  pure value := fun s => hR.pure (value, s)
  bind x₁ x₂ k₁ k₂ first rest := fun s =>
    hR.bind (x₁.run s) (x₂.run s) (fun p => (k₁ p.1).run p.2) (fun p => (k₂ p.1).run p.2) (first s)
      (fun p => rest p.1 p.2)

/-- Lifting related base computations gives related state transformers. -/
theorem lift_lift {σ : Type} {R : ∀ α : Type, m₁ α → m₂ α → Prop} (hR : Relational R) {α : Type}
    (x₁ : m₁ α) (x₂ : m₂ α) (related : R α x₁ x₂) :
    Lift σ R α (StateT.lift x₁) (StateT.lift x₂) := fun s =>
  hR.bind x₁ x₂ (fun value => Pure.pure (value, s)) (fun value => Pure.pure (value, s)) related
    (fun value => hR.pure (value, s))

variable {R : ∀ α : Type, m₁ α → m₂ α → Prop}

/-- The owned AD-hash resume transports related hash leaves. -/
theorem derive_rel (hR : Relational R)
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request)) (pending : RegistrationBoundKeySchedule.PublicAd) :
    R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash₁ pending)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash₂ pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  cases (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error => exact hR.pure _
  | div => exact hR.pure _
  | ok request => exact hR.bind _ _ _ _ (hashes request) (fun reply => hR.pure _)

/-- The occupancy continuation (owned resume, AD hash, reservation only after a successful AD phase, completion) transports related leaves. -/
theorem afterOccupancy_rel (hR : Relational R) {Encoded : Type}
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request))
    (reserve₁ : m₁ Bool) (reserve₂ : m₂ Bool) (reserves : R _ reserve₁ reserve₂)
    (finish₁ : Finish m₁ Encoded) (finish₂ : Finish m₂ Encoded)
    (finishes : ∀ control reference initial, R _ (finish₁ control reference initial) (finish₂ control reference initial))
    (control : pqxdh.ServerState) (lookup : Lookup) (occupied : Bool) :
    R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash₁ reserve₁ finish₁ control lookup occupied)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash₂ reserve₂ finish₂ control lookup
        occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact hR.pure _
  | div => exact hR.pure _
  | ok result =>
    cases result with
    | Err previous => exact hR.pure _
    | Ok pending =>
      refine hR.bind _ _ _ _ (derive_rel hR hash₁ hash₂ hashes pending) (fun hashed => ?_)
      cases hashed with
      | fail error => exact hR.pure _
      | div => exact hR.pure _
      | ok derived =>
        cases derived with
        | Err previous => exact hR.pure _
        | Ok initial =>
          refine hR.bind _ _ _ _ reserves (fun admitted => ?_)
          cases admitted with
          | false => exact hR.pure _
          | true => exact finishes control lookup.ready.reference initial

/-- The pin continuation (completion lookup, preflight, occupancy) transports related leaves. -/
theorem afterPin_rel (hR : Relational R) {Encoded : Type}
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request))
    (reserve₁ : m₁ Bool) (reserve₂ : m₂ Bool) (reserves : R _ reserve₁ reserve₂)
    (present₁ : U64 → m₁ Bool) (present₂ : U64 → m₂ Bool) (presents : ∀ keyId, R _ (present₁ keyId) (present₂ keyId))
    (finish₁ : Finish m₁ Encoded) (finish₂ : Finish m₂ Encoded)
    (finishes : ∀ control reference initial, R _ (finish₁ control reference initial) (finish₂ control reference initial))
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash₁ reserve₁ present₁ finish₁ control ready
        application result)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash₂ reserve₂ present₂ finish₂ control ready
        application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error => exact hR.pure _
  | div => exact hR.pure _
  | ok chosen =>
    cases chosen with
    | none => exact hR.pure _
    | some pin =>
      dsimp only
      cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
      | fail error => exact hR.pure _
      | div => exact hR.pure _
      | ok began =>
        cases began with
        | Err previous => exact hR.pure _
        | Ok lookup =>
          dsimp only
          cases RegistrationServerSdkSource.preflight application lookup.keyId with
          | false => exact hR.pure _
          | true =>
            exact hR.bind _ _ _ _ (presents lookup.keyId) (fun occupied =>
              afterOccupancy_rel hR hash₁ hash₂ hashes reserve₁ reserve₂ reserves finish₁ finish₂ finishes control lookup occupied)

/-- The completion stage (stored pin, then the pin continuation) transports related leaves. -/
theorem stage_complete_rel (hR : Relational R) {Encoded : Type}
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request))
    (pin₁ : m₁ (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pin₂ : m₂ (RustM (core.option.Option session.ServerAuthenticationPin))) (pins : R _ pin₁ pin₂)
    (reserve₁ : m₁ Bool) (reserve₂ : m₂ Bool) (reserves : R _ reserve₁ reserve₂)
    (present₁ : U64 → m₁ Bool) (present₂ : U64 → m₂ Bool) (presents : ∀ keyId, R _ (present₁ keyId) (present₂ keyId))
    (finish₁ : Finish m₁ Encoded) (finish₂ : Finish m₂ Encoded)
    (finishes : ∀ control reference initial, R _ (finish₁ control reference initial) (finish₂ control reference initial))
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8) :
    R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash₁ pin₁ reserve₁ present₁ finish₁ control ready
        application)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash₂ pin₂ reserve₂ present₂ finish₂ control ready
        application) :=
  hR.bind _ _ _ _ pins (fun current =>
    afterPin_rel hR hash₁ hash₂ hashes reserve₁ reserve₂ reserves present₁ present₂ presents finish₁ finish₂ finishes control ready
      application current)

/-- The completion commit (service reply, then the control commit on the frontend state) transports related services. -/
theorem finished_rel (hR : Relational R) {Encoded : Type} (service₁ : Service m₁ Encoded) (service₂ : Service m₂ Encoded)
    (services : ∀ control reference initial, R _ (service₁ control reference initial) (service₂ control reference initial))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Lift _ R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service₁ control reference initial)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service₂ control reference initial) :=
  (lift_relational hR).bind _ _ _ _ (lift_lift hR _ _ (services control reference initial))
    (fun result => fun before => hR.pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result before))

/-- The frontend completion (lifted leaves on the frontend state) transports related leaves. -/
theorem complete_rel (hR : Relational R) {Encoded : Type}
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request))
    (pin₁ : session.ServerAuthenticationPin → m₁ (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pin₂ : session.ServerAuthenticationPin → m₂ (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pins : ∀ current, R _ (pin₁ current) (pin₂ current))
    (reserve₁ : m₁ Bool) (reserve₂ : m₂ Bool) (reserves : R _ reserve₁ reserve₂)
    (present₁ : U64 → m₁ Bool) (present₂ : U64 → m₂ Bool) (presents : ∀ keyId, R _ (present₁ keyId) (present₂ keyId))
    (service₁ : Service m₁ Encoded) (service₂ : Service m₂ Encoded)
    (services : ∀ control reference initial, R _ (service₁ control reference initial) (service₂ control reference initial))
    (ready : Server) (application : Slice U8) :
    Lift _ R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash₁ pin₁ reserve₁ present₁ service₁ ready
        application)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash₂ pin₂ reserve₂ present₂ service₂ ready
        application) := fun before =>
  stage_complete_rel (lift_relational hR) _ _ (fun request => lift_lift hR _ _ (hashes request)) _ _
    (lift_lift hR _ _ (pins before.pin)) _ _ (lift_lift hR _ _ reserves) _ _ (fun keyId => lift_lift hR _ _ (presents keyId))
    _ _ (finished_rel hR service₁ service₂ services) before.control ready application before

/-- The complete one-use Build frontend transports related leaves, from every frontend state, on every handle and application. -/
theorem build_rel (hR : Relational R) {Encoded : Type}
    (hash₁ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₁)
    (hash₂ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m₂)
    (hashes : ∀ request, R _ (hash₁ request) (hash₂ request))
    (pin₁ : session.ServerAuthenticationPin → m₁ (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pin₂ : session.ServerAuthenticationPin → m₂ (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pins : ∀ current, R _ (pin₁ current) (pin₂ current))
    (reserve₁ : m₁ Bool) (reserve₂ : m₂ Bool) (reserves : R _ reserve₁ reserve₂)
    (present₁ : U64 → m₁ Bool) (present₂ : U64 → m₂ Bool) (presents : ∀ keyId, R _ (present₁ keyId) (present₂ keyId))
    (service₁ : Service m₁ Encoded) (service₂ : Service m₂ Encoded)
    (services : ∀ control reference initial, R _ (service₁ control reference initial) (service₂ control reference initial))
    (handle : Nat) (application : Option (Slice U8)) :
    Lift _ R _ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash₁ pin₁ reserve₁ present₁ service₁ handle
        application)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash₂ pin₂ reserve₂ present₂ service₂ handle
        application) := by
  intro before
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk taken current =>
  cases taken with
  | none => exact hR.pure _
  | some ready =>
    cases application with
    | none => exact hR.pure _
    | some bytes =>
      exact complete_rel hR hash₁ hash₂ hashes pin₁ pin₂ pins reserve₁ reserve₂ reserves present₁ present₂ presents service₁ service₂
        services ready bytes current

end Generic

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Relational' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Relational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Lift' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.lift_relational' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.lift_relational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.lift_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.lift_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.derive_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.derive_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.afterOccupancy_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.afterOccupancy_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.afterPin_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.afterPin_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.stage_complete_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.stage_complete_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.finished_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.finished_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.complete_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.complete_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_rel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_rel
