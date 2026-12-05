-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields

/-! Live KEM service interface with read routing (forward-secrecy lane, KEM-first root route).

The archival KEM-first route runs the actual native source as a client of the ordinary indexed KEM service `ArchivalKemInterface.Spec`: the client keeps the masked native server state and asks a private pool for every KEM key operation. A live adversary may additionally read private fields of the running protocol state. This module shows that such a read needs no new service query. It is routed as follows:

- the client first issues the existing `get` query, which returns the masked client state;
- a read of a Beacon KEM field whose owner is still in a pre-establishment phase (the phase guard `kemLive`) becomes the existing pool query `reveal` of the owner's creation handle;
- every other read is answered by the pure native getter `LiveDisclosureNativeFields.read`, evaluated on the masked client state with an empty pool, which is exact because the mask only clears a field no read inspects and only KEM reads consult the pool.

The per-query law `read_route` proves, for every request and every native state, that the routed read run on the unchanged archival implementation returns exactly `LiveDisclosureNativeFields.read` of the native state. It also gives the exact successor state: only the pool's write-only analysis transcript may change, by the reveal entry, and the pool keys never change. There is no premise beyond the configuration and the state, and no probability term. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The live KEM service is the unchanged archival ordinary indexed KEM service: reads compile to its existing `get` and pool `reveal` queries, so no read summand is needed. -/
abbrev Spec (n : Nat) (source : RegistrationNativeMldsa.Source) (E KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK

local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-! ### The phase guard and the routed read -/

/-- A Beacon KEM field is readable exactly in the three pre-establishment phases. -/
def kemLive (owner : RegistrationNativeBeaconFrontend.Owner source) : Bool :=
  match owner.phase with
  | .fresh | .freshWithCoins _ | .initSent _ _ => true
  | _ => false

/-- The phase guard is exactly the guard of the native KEM field read: a live owner reads its own creation slot, any other phase reads nothing. -/
theorem phaseSecret_kem (pool : PqxdhLiveKemBirth.Pool KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret pool .kem owner =
      if kemLive owner then (pool.keys[owner.kemHandle]?).map (fun pair => Secret.kem pair.2) else none := by
  unfold kemLive RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
  cases owner.phase <;> rfl

/-- The masked client state, obtained with the existing `get` query. -/
noncomputable def getClient : OracleComp (Spec n source E KemSK) (RegistrationNativeKemServerState.State n source) :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get

/-- The existing pool `reveal` query for one creation handle. -/
noncomputable def revealKem (handle : Nat) : OracleComp (Spec n source E KemSK) (Option (Secret source KemSK)) :=
  (Option.map Secret.kem) <$> (Spec n source E KemSK).query (.inr (.inl (.reveal handle)))

/-- The read answered from the masked client: a live Beacon KEM field is routed to the pool, every other request is the pure native getter. -/
noncomputable def answer (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (request : Request)
    (client : RegistrationNativeKemServerState.State n source) :
    OracleComp (Spec n source E KemSK) (Option (Secret source KemSK)) :=
  match request with
  | .beacon index .kem => match client.beacons[index]? with
    | none => pure none
    | some owner => if kemLive owner then revealKem owner.kemHandle else pure none
  | request => pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (RegistrationNativeKemServerState.toNative client PqxdhLiveKemBirth.empty))

/-- The routed read: one `get`, and only a live Beacon KEM field additionally reveals the owner's creation handle. -/
noncomputable def readProgram (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (request : Request) :
    OracleComp (Spec n source E KemSK) (Option (Secret source KemSK)) :=
  getClient >>= answer created credential request

/-- The pool after a routed read: a live Beacon KEM field records its reveal in the analysis transcript, every other read leaves the pool unchanged. -/
def revealed (request : Request) (native : Native) : PqxdhLiveKemBirth.Pool KemSK :=
  match request with
  | .beacon index .kem => match native.beacons[index]? with
    | none => native.pool
    | some owner => if kemLive owner then
        PqxdhLiveKemBirth.record (.reveal owner.kemHandle) ((native.pool.keys[owner.kemHandle]?).map Prod.snd) native.pool
      else native.pool
  | _ => native.pool

/-- A routed read never changes the pool keys. -/
theorem revealed_keys (request : Request) (native : Native) : (revealed request native).keys = native.pool.keys := by
  unfold revealed
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- A routed read changes the pool at most in its write-only analysis transcript. -/
theorem revealed_erase (request : Request) (native : Native) :
    { revealed request native with transcript := [] } = { native.pool with transcript := [] } := by
  have keys := revealed_keys request native
  cases pool : revealed request native
  rw [pool] at keys
  simp only at keys
  rw [keys]

variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

/-- The masked client with an empty pool has every non-KEM read of the native state. -/
theorem read_masked (request : Request) (native : Native) (notKem : ∀ index, request ≠ .beacon index .kem) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        (RegistrationNativeKemServerState.toNative (RegistrationNativeKemServerState.project native)
          (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native := by
  rcases request with owner | owner | ⟨index, field⟩ | session | session | owner | owner | ⟨owner, sequence⟩
  · cases owner <;> rfl
  · cases owner <;> rfl
  · cases field with
    | kem => exact absurd rfl (notKem index)
    | prekey =>
      show (native.beacons[index]?).bind (fun owner =>
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret PqxdhLiveKemBirth.empty .prekey owner) =
        (native.beacons[index]?).bind (fun owner =>
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret native.pool .prekey owner)
      congr 1
      funext owner
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
      cases owner.phase <;> rfl
    | oneTime =>
      show (native.beacons[index]?).bind (fun owner =>
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret PqxdhLiveKemBirth.empty .oneTime owner) =
        (native.beacons[index]?).bind (fun owner =>
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret native.pool .oneTime owner)
      congr 1
      funext owner
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
      cases owner.phase <;> rfl
  · rfl
  · rfl
  · cases owner <;> rfl
  · cases owner <;> rfl
  · cases owner <;> rfl

/-- Every read other than a Beacon KEM field is answered without any service query, by the native getter of the native state. -/
theorem answer_plain (request : Request) (native : Native) (notKem : ∀ index, request ≠ .beacon index .kem) :
    answer (n := n) (E := E) created credential request (RegistrationNativeKemServerState.project native) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native) := by
  rw [← read_masked created credential request native notKem]
  rcases request with owner | owner | ⟨index, field⟩ | session | session | owner | owner | ⟨owner, sequence⟩
  all_goals first
    | rfl
    | (cases field with
        | kem => exact absurd rfl (notKem index)
        | prekey => rfl
        | oneTime => rfl)

/-! ### Per-query laws on the archival implementation -/

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

variable [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `get` returns the masked client state of the native state and changes no backend coordinate. -/
theorem get_run (before : Native × P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
      (getClient (n := n) (source := source) (E := E) (KemSK := KemSK))).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativeKemServerState.project before.1,
        RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) := by
  unfold getClient RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project
  rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask_idempotent]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Per-query read routing law: on the unchanged archival implementation, the routed read returns exactly the native read of the projected state, and the successor state is the projected state whose pool has at most recorded the reveal. -/
theorem read_route (request : Request) (before : Native × P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
      (readProgram (n := n) (E := E) created credential request)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1,
        ((RegistrationNativeKemServerState.project before.1, before.2), revealed request before.1)) := by
  unfold readProgram
  rw [simulateQ_bind, StateT.run_bind, get_run, pure_bind]
  dsimp only
  have beacons : (RegistrationNativeKemServerState.project before.1).beacons = before.1.beacons := rfl
  by_cases isKem : ∃ index, request = .beacon index .kem
  · obtain ⟨index, rfl⟩ := isKem
    cases found : before.1.beacons[index]? with
    | none =>
      simp [answer, beacons, found, revealed, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
        RegistrationNativePlatformPublicAdapterArchivalKemNative.project]
    | some owner =>
      simp only [answer, beacons, found, revealed, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
        Option.bind_some, phaseSecret_kem]
      cases kemLive owner
      · simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure]
        rfl
      · simp only [ite_true, revealKem, simulateQ_map, simulateQ_spec_query, StateT.run_map]
        simp [RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
          RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl,
          RegistrationNativePlatformPublicAdapterArchivalKemNative.project, StateT.run]
        rfl
  · have notKem : ∀ index, request ≠ .beacon index .kem := fun index same => isKem ⟨index, same⟩
    have plain : revealed request before.1 = before.1.pool := by
      rcases request with owner | owner | ⟨index, field⟩ | session | session | owner | owner | ⟨owner, sequence⟩
      all_goals first
        | rfl
        | (cases field with
            | kem => exact absurd rfl (notKem index)
            | prekey => rfl
            | oneTime => rfl)
    rw [answer_plain created credential request before.1 notKem, plain]
    rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The returned value of the routed read is exactly the native read. -/
theorem read_value (request : Request) (before : Native × P) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
      (readProgram (n := n) (E := E) created credential request)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1) := by
  rw [read_route, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.phaseSecret_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.phaseSecret_kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.answer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed_keys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.get_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.get_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.answer_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.answer_plain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_value
