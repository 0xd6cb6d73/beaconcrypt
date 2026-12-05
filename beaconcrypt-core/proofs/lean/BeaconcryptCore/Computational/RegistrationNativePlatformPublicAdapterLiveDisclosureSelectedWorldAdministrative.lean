-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
/-! Genuine World administration preserves all existing opaque selected-material slots. New concrete installs and persistent seed64 resolutions are lifted as known material only at the new kernel. Original occupancy, role-use and owner-phase checks remain before resolution; the whole state is never projected to native and relifted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative
open Classical
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
variable {n : Nat} {P A : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

noncomputable def resolve (role : Role) : KernelRef n → StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Kernel
  | .known kernel => pure (knownKernel kernel)
  | .hidden slot => fun before => do
      let result ← simulateQ PqxdhServerAuthCtxAmbient.coin ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)
      pure (knownKernel (PqxdhRecordLiftWorld.kernel role result.1), { before with seeds := result.2 })

def Unused (before : State n) (role : Role) : KernelRef n → Prop
  | .known _ => True
  | .hidden slot => before.used slot role = false

def markUsed (before : State n) (role : Role) : KernelRef n → State n
  | .known _ => before
  | .hidden slot => { before with used := Function.update before.used slot (Function.update (before.used slot) role true) }

noncomputable def installServer (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) :
    StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Bool := fun before =>
  match before.server with
  | none => pure (false, before)
  | some server =>
      if server.records.server.peers keyId = none ∧ Unused before .server reference then do
        let resolved ← (resolve .server reference).run before
        let next := markUsed resolved.2 .server reference
        let peers := Function.update server.records.server.peers keyId
          (some ⟨identity.identity, resolved.1, identity.associatedArray server.records.server.identity⟩)
        pure (true, { next with server := some { server with records := { server.records with server := { server.records.server with peers := peers } } } })
      else pure (false, before)

noncomputable def installBeacon (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) :
    StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Bool := fun before =>
  if before.owners[owner]? = some (.inactive .initSent) ∧ Unused before .beacon reference then do
    let resolved ← (resolve .beacon reference).run before
    let next := markUsed resolved.2 .beacon reference
    pure (true, { next with owners := before.owners.set owner (.established shell resolved.1) })
  else pure (false, before)

noncomputable def capability : QueryImpl (CapabilitySpec n) (StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .peerPresent keyId => fun before => pure ((before.server.bind fun server => server.records.server.peers keyId).isSome, before)
  | .ownerPresent owner => fun before => pure ((before.owners[owner]?).isSome, before)
  | .appendOwner _ _ phase => fun before => pure (before.owners.length, { before with owners := before.owners ++ [.inactive phase] })
  | .advanceOwner owner phase => fun before =>
      match before.owners[owner]? with
      | some (.inactive previous) =>
          if PqxdhRecordLiftWorld.LegalAdvance previous phase then
            pure (true, { before with owners := before.owners.set owner (.inactive phase) })
          else pure (false, before)
      | _ => pure (false, before)
  | .installServer keyId identity reference => installServer keyId identity reference
  | .installBeacon owner shell reference => installBeacon owner shell reference
  | .hash bytes => fun before => do
      let digest ← PqxdhServerAuthCtxAmbient.hash bytes
      pure (digest, before)

def chargeEffect (query : (EnvEffects n).Domain) (before : State n) : State n :=
  let kind := effectKind query
  { before with effects := Function.update before.effects kind (before.effects kind + 1) }

noncomputable def effects : QueryImpl (EnvEffects n) (StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl coin => fun before => do
      let reply ← simulateQ PqxdhServerAuthCtxAmbient.coin (unifSpec.query coin : ProbComp _)
      pure (reply, chargeEffect (.inl coin) before)
  | .inr request => fun before => (capability request).run (chargeEffect (.inr request) before)

abbrev M (n : Nat) (P A : Type) := StateT (State n) (StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)) A

noncomputable def initializeWorld (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) : M n P Unit := fun before =>
  match before.server with
  | some _ => pure ((), before)
  | none => pure ((), { before with server := some (knownServer (PqxdhRecordLiftWorld.importedServer created)) })

/-- The exact old persistent seed sampler and all its free uniform queries are retained, with only the new kernel represented as known. -/
theorem resolve_source (key : RootOutput) (role : Role) (reference : KernelRef n) (before : State n) :
    Prod.map (RawCtxSelectedMessageReveals.nativeKernel key) (native key) <$> (resolve role reference).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve role reference).run (native key before) := by
  cases reference with
  | known kernel => simp only [resolve, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve,
      StateT.run_pure, map_pure, Prod.map_def, known_kernel]
  | hidden slot =>
    simp only [resolve, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run,
      bind_pure_comp, Functor.map_map, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, Prod.map_def, known_kernel]

/-- Role-use bookkeeping changes no kernel slot and commutes with the full native state projection. -/
theorem markUsed_source (key : RootOutput) (before : State n) (role : Role) (reference : KernelRef n) :
    native key (markUsed before role reference) =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.markUsed (native key before) role reference := by
  cases reference <;> rfl

/-- Actual duplicate or cold initialization retains all existing opaque slots and the same complete source platform state. -/
theorem initialize_source (key : RootOutput) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (before : State n) (previous : P) :
    (fun result => ((result.1.1, native key result.1.2), result.2)) <$>
      ((initializeWorld created).run before).run previous =
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld created).run (native key before)).run previous := by
  cases found : before.server <;>
    simp only [initializeWorld, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld,
      StateT.run, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, found, Option.map_none, Option.map_some, pure_apply, map_pure, known_server]

private theorem unused_source (key : RootOutput) (before : State n) (role : Role) (reference : KernelRef n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.Unused (native key before) role reference ↔ Unused before role reference := by
  cases reference <;> rfl

private theorem ready_source (key : RootOutput) (owner : Nat) (before : State n) :
    (native key before).owners[owner]? = some (.inactive .initSent) ↔ before.owners[owner]? = some (.inactive .initSent) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, List.getElem?_map]
  cases found : before.owners[owner]? with
  | none => simp
  | some phase => cases phase <;> simp [nativePhase]

/-- Actual Server installation preserves every earlier opaque slot and updates precisely the assigned native peer. -/
theorem installServer_source (key : RootOutput) (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    Prod.map id (native key) <$> (installServer keyId identity reference).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer keyId identity reference).run (native key before) := by
  have servers : (native key before).server = before.server.map (nativeServer key) := rfl
  unfold installServer RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer
  simp only [StateT.run, servers]
  cases found : before.server with
  | none => simp [found, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native]
  | some server =>
    have absent : (nativeServer key server).records.server.peers keyId = none ↔ server.records.server.peers keyId = none := by
      simp only [nativeServer, RawCtxGenericRoleStorage.nativeServer, Option.map_eq_none_iff]
    simp only [Option.map_some, absent, unused_source]
    by_cases allowed : server.records.server.peers keyId = none ∧ Unused before .server reference
    · simp only [ite_eq_left allowed, bind_pure_comp]
      have resolved := resolve_source key .server reference before
      simp only [StateT.run] at resolved
      rw [← resolved]
      simp only [Functor.map_map]
      congr 1
      funext result
      cases reference <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, markUsed,
          RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.markUsed, nativeServer,
          RawCtxGenericRoleStorage.nativeServer, Prod.map_def, Function.update_apply, apply_ite]
      all_goals funext other; simp only [Function.update_apply]
    · simp only [ite_eq_right allowed, map_pure, Prod.map_def, id_eq]

/-- Actual Beacon installation preserves every other owner and all opaque slots, including refused and reused role attempts. -/
theorem installBeacon_source (key : RootOutput) (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    Prod.map id (native key) <$> (installBeacon owner shell reference).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon owner shell reference).run (native key before) := by
  unfold installBeacon RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon
  simp only [StateT.run, ready_source, unused_source]
  by_cases allowed : before.owners[owner]? = some (.inactive .initSent) ∧ Unused before .beacon reference
  · simp only [ite_eq_left allowed, bind_pure_comp]
    have resolved := resolve_source key .beacon reference before
    simp only [StateT.run] at resolved
    rw [← resolved]
    simp only [Functor.map_map]
    congr 1
    funext result
    cases reference <;>
      simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, markUsed,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.markUsed, nativePhase, List.map_set, Prod.map_def]
  · simp only [ite_eq_right allowed, map_pure, Prod.map_def, id_eq]

/-- Every literal administrative capability retains its complete native source operation, including refusals, phase guards and direct public hashing. -/
theorem capability_source (key : RootOutput) (query : (CapabilitySpec n).Domain) (before : State n) :
    Prod.map id (native key) <$> (capability query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run (native key before) := by
  cases query with
  | installServer keyId identity reference => exact installServer_source key keyId identity reference before
  | installBeacon owner shell reference => exact installBeacon_source key owner shell reference before
  | peerPresent keyId =>
    cases found : before.server with
    | none => simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, found]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, nativeServer,
          RawCtxGenericRoleStorage.nativeServer, found, peer]
  | ownerPresent owner =>
    simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, List.getElem?_map]
  | appendOwner identity prekey phase =>
    simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, nativePhase]
  | advanceOwner owner phase =>
    cases found : before.owners[owner]? with
    | none => simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, found]
    | some previous =>
      cases previous with
      | inactive previous =>
        by_cases legal : PqxdhRecordLiftWorld.LegalAdvance previous phase <;>
          simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
            RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, nativePhase, found, legal, List.map_set]
      | established ownerShell kernel =>
        simp [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native, nativePhase, found]
  | hash bytes =>
    simp only [capability, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      bind_pure_comp, Functor.map_map, Prod.map_def, id_eq]

/-- The original accounting increment changes only its effect counter and preserves every opaque kernel marker. -/
theorem chargeEffect_source (key : RootOutput) (query : (EnvEffects n).Domain) (before : State n) :
    native key (chargeEffect query before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect query (native key before) := rfl

/-- Every actual source coin, public hash and administrative attempt retains its exact free computation and charged effect ledger. -/
theorem effects_source (key : RootOutput) (query : (EnvEffects n).Domain) (before : State n) :
    Prod.map id (native key) <$> (effects query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run (native key before) := by
  cases query with
  | inl coin =>
    simp only [effects, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      bind_pure_comp, Functor.map_map, Prod.map_def, id_eq, chargeEffect_source]
  | inr request =>
    simpa only [effects, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      chargeEffect_source] using capability_source key request (chargeEffect (.inr request) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.resolve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.resolve_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.initialize_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.initialize_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.markUsed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.markUsed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.installServer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.installServer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.installBeacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.installBeacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.capability_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.capability_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.chargeEffect_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.chargeEffect_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.effects_source
