-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
/-! Roster/pool alignment on the live Word layer, part 1: the per-query frame of the root-model Word service.

The live record game runs every Server and Beacon callback against the root-model Word service (`ArchivalWordRootModel.service`): the native client state (Server, Beacon owner roster, parsed counter) sits next to the private symbolic KEM pool, the selected-getter phase, the private root trace and an arbitrary private root cache. This module fixes, for every single Word query and every root interpreter, how the two coordinates that matter for the KEM-key alignment can change.

- `RosterAligned pairs keys owners`: the public keys of the pool rows are exactly the stored Beacon KEM public keys, in order, and every pool row at an index below the length of the prepared family is the prepared pair at that index (`PoolPrefix`). `aligned_roster` reads the conclusion of `RosterPairs` off this invariant; `aligned_same` and `aligned_append` are the two ways the invariant is kept.
- `root_model_beacons`: the Beacon owner roster of the native client changes only at an explicit native Put, which installs the supplied roster (`afterWordBeacons`); this is the roster analogue of the existing parsed-counter source law `ServerWord.root_model_counter`, proved by the same case analysis.
- `root_model_keys`: every query other than the private pool creation leaf keeps the pool rows literally; `root_model_create`: the creation leaf returns the old row count and the public half of the appended row, and that row is the prepared pair at the old row count whenever the prepared family has one there (the reserved provider creation of `RegistrationNativeSecretWordKemEarlyKeys.create_reserved`; otherwise the fallback key generation of `RegistrationNativeSecretWordKemEarlyBirth.create_step`).
- `KeepsN` and `finish_keeps`: a Beacon owner-state program keeps the ordered owner KEM public keys on every supported outcome and for every oracle reply. The Word Beacon Finish body (`ArchivalWordBeaconFreeFinish.finish`: early abort phase, response authentication, logged agreement, first record, installation or abort) has this property; its owner changes are phase updates only (`updatePhase`), and every other step is read-only on the owner list (`RegistrationNativeBeaconFootprint` read-only receipts) or a World-only frontend whose outcomes are outcomes of the translated native program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)

section Lists
variable {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- Every pool row below the length of the prepared family is the prepared pair at its index. -/
def PoolPrefix (pairs keys : List (MlKem768PublicKey × KemSK)) : Prop :=
  ∀ index pair, keys[index]? = some pair → index < pairs.length → pairs[index]? = some pair

/-- Roster/pool alignment: the pool public keys are the stored Beacon KEM public keys in order, and the pool rows agree with the prepared family where it has rows. -/
def RosterAligned (pairs keys : List (MlKem768PublicKey × KemSK)) (owners : RegistrationNativeBeaconFrontend.State source) : Prop :=
  keys.map Prod.fst = owners.map RegistrationNativeBeaconFrontend.Owner.kemPublic ∧ PoolPrefix pairs keys

/-- The empty roster and the empty pool are aligned. -/
theorem aligned_empty (pairs : List (MlKem768PublicKey × KemSK)) :
    RosterAligned pairs ([] : List (MlKem768PublicKey × KemSK)) ([] : RegistrationNativeBeaconFrontend.State source) := by
  refine ⟨rfl, ?_⟩
  intro index pair found
  simp only [List.getElem?_nil] at found
  cases found

/-- Keeping the pool rows and the ordered owner public keys keeps the alignment. -/
theorem aligned_same (pairs keys : List (MlKem768PublicKey × KemSK)) (before after : RegistrationNativeBeaconFrontend.State source)
    (aligned : RosterAligned pairs keys before)
    (same : after.map RegistrationNativeBeaconFrontend.Owner.kemPublic = before.map RegistrationNativeBeaconFrontend.Owner.kemPublic) :
    RosterAligned pairs keys after :=
  ⟨aligned.1.trans same.symm, aligned.2⟩

/-- Appending one pool row and one owner with its public key keeps the alignment, provided the row is the prepared pair at the old row count whenever the prepared family has one there. -/
theorem aligned_append (pairs keys : List (MlKem768PublicKey × KemSK)) (pair : MlKem768PublicKey × KemSK)
    (before after : RegistrationNativeBeaconFrontend.State source) (aligned : RosterAligned pairs keys before)
    (reserved : ∀ prepared, pairs[keys.length]? = some prepared → pair = prepared)
    (appended : after.map RegistrationNativeBeaconFrontend.Owner.kemPublic =
      before.map RegistrationNativeBeaconFrontend.Owner.kemPublic ++ [pair.1]) :
    RosterAligned pairs (keys ++ [pair]) after := by
  refine ⟨by rw [List.map_append, aligned.1, appended]; rfl, ?_⟩
  intro index chosen found within
  by_cases earlier : index < keys.length
  · rw [List.getElem?_append_left earlier] at found
    exact aligned.2 index chosen found within
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at bound
    have last : index = keys.length := by omega
    subst index
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst chosen
    obtain ⟨prepared, available⟩ : ∃ prepared, pairs[keys.length]? = some prepared :=
      ⟨pairs[keys.length], List.getElem?_eq_getElem within⟩
    rw [available, reserved prepared available]

/-- The alignment yields the `RosterPairs` conclusion for one roster. -/
theorem aligned_roster (pairs keys : List (MlKem768PublicKey × KemSK)) (owners : RegistrationNativeBeaconFrontend.State source)
    (aligned : RosterAligned pairs keys owners) (index : Nat) (key : MlKem768PublicKey) (within : index < pairs.length)
    (found : (owners.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[index]? = some key) :
    (pairs[index]?).map Prod.fst = some key := by
  rw [← aligned.1, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨pair, row, same⟩ := found
  rw [aligned.2 index pair row within, Option.map_some, same]

end Lists

section Keys
variable {n : Nat} {I KemSK E P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "State" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))

private theorem pure_apply {T A : Type} (value : A) (before : T) :
    (pure value : StateT T ProbComp A) before = pure (value, before) := rfl

private theorem early_create (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (Nat × MlKem768PublicKey) × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl .create))).run before)) :
    ∃ pair, result.1 = (before.1.keys.length, pair.1) ∧ result.2.1.keys = before.1.keys ++ [pair] ∧
      ∀ prepared, pairs[before.1.keys.length]? = some prepared → pair = prepared := by
  cases available : pairs[before.1.keys.length]? with
  | none =>
    obtain ⟨pair, reply, keys, _⟩ := RegistrationNativeSecretWordKemEarlyBirth.create_step setup.baseImpl setup.kem selected pairs publicKey challenge
      before result supported
    refine ⟨pair, reply, keys, ?_⟩
    intro prepared absent
    cases absent
  | some prepared =>
    rw [RegistrationNativeSecretWordKemEarlyKeys.create_reserved setup.baseImpl setup.kem selected pairs publicKey challenge before prepared available,
      mem_support_pure_iff] at supported
    subst supported
    refine ⟨prepared, rfl, rfl, ?_⟩
    intro other same
    exact Option.some.inj same

/-- Every root-model query other than the private pool creation leaf keeps the private pool rows literally, for arbitrary root replies and caches. -/
theorem root_model_keys (exposed : Bool) (query : (WordSpec).Domain) (quiet : ¬Creates query) (before : State)
    (result : (WordSpec).Range query × State)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey
      challenge candidate root exposed query).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨actual, supported, rfl⟩ := called
    cases poolQuery with
    | create => exact False.elim (quiet trivial)
    | decapsulate handle ciphertext =>
      exact RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge _
        (by simp [RegistrationNativeSecretWordKemEarlyKeys.Creates]) before.1.2.1 actual supported
    | reveal handle =>
      exact RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge _
        (by simp [RegistrationNativeSecretWordKemEarlyKeys.Creates]) before.1.2.1 actual supported
  · cases exposed <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, StateT.lift, Bool.false_eq_true, ite_false, ite_true, Functor.map_map, support_map] at called
    all_goals try simp only [bind_pure_comp, Functor.map_map, support_map] at called
    all_goals obtain ⟨actual, supported, rfl⟩ := called
    · obtain ⟨encapsulated, _, rfl⟩ := supported
      rfl
    · exact RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge _
        (by simp [RegistrationNativeSecretWordKemEarlyKeys.Creates]) before.1.2.1 actual supported
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      StateT.run, pure_apply, map_pure, mem_support_pure_iff] at called
    cases called
    rfl

/-- The private pool creation leaf returns the old row count and the public half of the one appended row; the row is the prepared pair at the old row count whenever the prepared family has one there. -/
theorem root_model_create (exposed : Bool) (before : State) (result : (Nat × MlKem768PublicKey) × State)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey
      challenge candidate root exposed (.inr (.inl (.inl (.inr (.inl .create)))))).run before)) :
    ∃ pair, result.1 = (before.1.2.1.1.keys.length, pair.1) ∧ result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ [pair] ∧
      (∀ prepared, pairs[before.1.2.1.1.keys.length]? = some prepared → pair = prepared) ∧ result.2.1.1 = before.1.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, Functor.map_map, support_map] at called
  obtain ⟨actual, supported, rfl⟩ := called
  obtain ⟨pair, reply, keys, reserved⟩ := early_create setup selected pairs publicKey challenge before.1.2.1 actual supported
  exact ⟨pair, reply, keys, reserved, rfl⟩

end Keys

section Beacons
variable {n : Nat} {I KemSK P E Cache Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "NativeState" => Client × P
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- The Beacon roster requested by one native/Current callback: an explicit Put installs its supplied roster, every other callback keeps it. -/
def afterAmbientBeacons
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : NativeState) : RegistrationNativeBeaconFrontend.State source :=
  match query with | .inl (.put after) => after.beacons | _ => before.1.beacons

/-- The Beacon roster requested by one Word query: only the embedded native callbacks can request a change. -/
def afterWordBeacons (query : (WordSpec).Domain) (before : WordState) : RegistrationNativeBeaconFrontend.State source :=
  match query with | .inl ambientQuery => afterAmbientBeacons ambientQuery before.1 | _ => before.1.1.beacons

private theorem beacons_map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem packed_server_beacons
    (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value)
    (before : NativeState) (result : Value × NativeState)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.server (source := source) work)).run before)) :
    result.2.1.beacons = before.1.beacons := by
  simp only [RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, beacons_map_apply, Functor.map_map] at called
  exact let ⟨_actual, _called, same⟩ := mem_support_map_peel _ _ called
    congrArg (fun result : Value × NativeState => result.2.1.beacons) same

private theorem packed_record_beacons
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : NativeState)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × NativeState)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (fun current => Prod.map id RegistrationNativeKemServerState.mask <$>
        (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route query).run current)).run before)) :
    result.2.1.beacons = before.1.beacons := by
  rcases query with serverQuery | ⟨owner, ownerQuery⟩
  case inr =>
    cases ownerQuery
    all_goals cases found : before.1.beacons[owner]?
    all_goals simp only [RegistrationNativePlatformPackedState.pack,
      RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryKemHandler.world,
      found, StateT.run, beacons_map_apply, StateT.monad_pure_def, StateT.pure,
      Functor.map_map, map_pure, mem_support_pure_iff] at called
    all_goals first
      | exact congrArg (fun result : _ × NativeState => result.2.1.beacons) called
      | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
          congrArg (fun result : _ × NativeState => result.2.1.beacons) same)
  all_goals simp only [RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryKemHandler.world,
    StateT.run, beacons_map_apply, Functor.map_map] at called
  exact let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
    congrArg (fun result : _ × NativeState => result.2.1.beacons) same

section Current
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain
variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem current_beacons (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : NativeState) (result : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Range query × NativeState)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query)).run before)) :
    result.2.1.beacons = before.1.beacons := by
  cases query with
  | pin => exact packed_server_beacons (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins) before result called
  | authenticate pin packet =>
    exact packed_server_beacons (RegistrationNativePlatformSourceAccept.authenticate
      RegistrationNativePlatformMldsaProgram.coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      route source.verify pin packet) before result called
  | retain accepted =>
    exact packed_server_beacons (RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationServerNativeSource.retain created accepted)) before result called
  | build handle application =>
    exact packed_server_beacons (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
      setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
      (RegistrationNativeMldsa.owned source credential) helper writer handle application) before result called
  | record query => exact packed_record_beacons setup wire reserveFrame route query before result called
  | _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPackedState.pack, StateT.lift, StateT.run,
      bind_pure_comp, beacons_map_apply, Functor.map_map] at called
    exact let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
      congrArg (fun result : _ × NativeState => result.2.1.beacons) same

/-- The native/Current service changes the Beacon roster only when its explicit native Put supplies a replacement. -/
theorem ambient_beacons (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : NativeState) (result : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Range query × NativeState)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
      setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    result.2.1.beacons = afterAmbientBeacons query before := by
  cases query with
  | inr current => exact current_beacons setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer current before result called
  | inl nativeQuery =>
    cases nativeQuery
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativeKemServerInterface.other, RegistrationNativeKemServerInterface.server,
      StateT.run, map_pure, Functor.map_map, mem_support_pure_iff] at called
    all_goals first
      | exact congrArg (fun result : _ × NativeState => result.2.1.beacons) called
      | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
          congrArg (fun result : _ × NativeState => result.2.1.beacons) same)

end Current

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)

private theorem mode_query_beacons (exposed : Bool) (query : (WordSpec).Domain) (before : WordState)
    (result : (WordSpec).Range query × WordState)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup nativeAmbient selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.1.1.beacons = afterWordBeacons query before := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  case inl =>
    change result ∈ support ((fun actual => (actual.1, (actual.2, before.2))) <$>
      (nativeAmbient ambientQuery).run before.1) at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact ambient_beacons setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer checks representation ambientQuery before.1 actual sampled
  case inr.inl.inl.inl =>
    change result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).wordKernel (.inl (.inl otherQuery))).run before) at called
    rw [(RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).word_other otherQuery] at called
    exact let ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ called
      (congrArg (fun result : _ × WordState => result.2.1.1.beacons) same).trans
        (ambient_beacons setup wire route created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer checks representation
          (.inl (.primitive otherQuery)) before.1 actual sampled)
  case inr.inl.inl.inr.inr =>
    cases exposed
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, StateT.lift, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp, Functor.map_map] at called
    all_goals exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
      congrArg (fun result : _ × WordState => result.2.1.1.beacons) same)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, StateT.monad_pure_def, StateT.pure, Functor.map_map, map_pure, mem_support_pure_iff] at called
  all_goals first
    | exact congrArg (fun result : _ × WordState => result.2.1.1.beacons) called
    | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
        congrArg (fun result : _ × WordState => result.2.1.1.beacons) same)

/-- An arbitrary private root/cache oracle cannot change the Beacon owner roster; it changes only at an explicit native Put, which installs the supplied roster. -/
theorem root_model_beacons
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (query : (WordSpec).Domain) (before : WordState × Cache)
    (result : (WordSpec).Range query × (WordState × Cache))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed query).run before)) :
    result.2.1.1.1.beacons = afterWordBeacons query before.1 := by
  rcases query with ambientQuery | ((primitive | request) | hmacQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run] at called
  all_goals obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  all_goals first
    | rfl
    | exact mode_query_beacons setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate exposed _ before.1 actual sampled

end Beacons

open RegistrationNativeBeaconFrontend (M Owner)

section Generic
variable {J Auxiliary : Type} {spec : OracleSpec J} {source : RegistrationNativeMldsa.Source}
local notation "OwnerM" => StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary) (OracleComp spec))

/-- Every supported outcome of an owner-state program keeps the ordered owner KEM public keys, for every oracle reply. -/
def KeepsN {Value : Type} (work : OwnerM Value) : Prop :=
  ∀ owners environment result, result ∈ support ((work.run owners).run environment) →
    result.1.2.map Owner.kemPublic = owners.map Owner.kemPublic

private theorem pure_keeps {Value : Type} (value : Value) : KeepsN (spec := spec) (source := source) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  rfl

private theorem bind_keeps {A B : Type} (work : OwnerM A) (next : A → OwnerM B)
    (first : KeepsN work) (rest : ∀ value, KeepsN (next value)) : KeepsN (work >>= next) := by
  intro owners environment result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  exact (rest middle.1.1 middle.1.2 middle.2 result continued).trans (first owners environment middle reached)

private theorem get_keeps {Value : Type} (next : RegistrationNativeBeaconFrontend.State source → OwnerM Value)
    (rest : ∀ owners, KeepsN (next owners)) : KeepsN (get >>= next) := by
  intro owners environment result supported
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at supported
  exact rest owners owners environment result supported

end Generic

section Native
variable {n : Nat} {KemSK Auxiliary : Type} {source : RegistrationNativeMldsa.Source}

private theorem lift_keeps {Value : Type} (work : StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) Value) :
    KeepsN (StateT.lift work : M n KemSK source Auxiliary Value) := by
  intro owners environment result supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨middle, _, returned⟩ := supported
  cases returned
  rfl

private theorem simulate_keeps {Query Value : Type} {spec : OracleSpec Query}
    (implementation : QueryImpl spec (M n KemSK source Auxiliary))
    (law : ∀ query, KeepsN (implementation query)) (work : OracleComp spec Value) :
    KeepsN (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_keeps _ _ (law query) ih

private theorem set_kems (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) (current next : Owner source)
    (found : owners[index]? = some current) (same : next.kemPublic = current.kemPublic) :
    (owners.set index next).map Owner.kemPublic = owners.map Owner.kemPublic := by
  apply List.ext_getElem?
  intro position
  simp only [List.getElem?_map, List.getElem?_set']
  by_cases here : index = position
  · subst here
    simp [found, same]
  · simp [here]

private theorem updatePhase_keeps (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    KeepsN (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) index phase) := by
  intro owners environment result supported
  simp only [RegistrationNativeBeaconFrontend.updatePhase, modify, modifyGet, StateT.run] at supported
  subst supported
  dsimp only
  cases found : owners[index]? with
  | none => rfl
  | some current => exact set_kems owners index current { current with phase := phase } found rfl

private theorem effect_keeps (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    KeepsN (RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) query) := lift_keeps _

private theorem sample_keeps {Value : Type} (work : ProbComp Value) :
    KeepsN (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) work) := by
  unfold RegistrationNativeBeaconFrontend.sample
  exact simulate_keeps (spec := unifSpec) (fun query => RegistrationNativeBeaconFrontend.effect (.inl query)) (fun _ => effect_keeps _) work

private theorem abort_keeps (owner : Owner source) :
    KeepsN (RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) owner) :=
  bind_keeps _ _ (effect_keeps _) (fun _ => pure_keeps _)

private theorem readonly_keeps {Value : Type} (work : M n KemSK source Auxiliary Value)
    (readonly : RegistrationNativeBeaconFootprint.ReadOnly work) : KeepsN work := by
  intro owners environment result supported
  rw [readonly owners environment result supported]

private theorem abort_pure_keeps {Value : Type} (owner : Owner source) (value : Value) :
    KeepsN ((RegistrationNativeBeaconFrontend.abort owner *> pure value) : M n KemSK source Auxiliary Value) := by
  rw [seqRight_eq_bind]
  exact bind_keeps _ _ (abort_keeps owner) (fun _ => pure_keeps value)

/-- The pre-verification rejection write-back (c5ed42a8) changes only one owner's phase. -/
private theorem restored_keeps {Value : Type} (index : Nat) (owner : Owner source) (value : Value) :
    KeepsN ((RegistrationNativeBeaconFrontend.updatePhase index owner.phase *> pure value) : M n KemSK source Auxiliary Value) := by
  rw [seqRight_eq_bind]
  exact bind_keeps _ _ (updatePhase_keeps index _) (fun _ => pure_keeps value)

private theorem install_keeps (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    KeepsN (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner completed) := by
  unfold RegistrationNativePlatformBeaconFinish.install
  split
  · exact pure_keeps _
  · exact pure_keeps _
  · apply bind_keeps _ _ (effect_keeps _)
    intro installed
    cases installed with
    | false => exact abort_pure_keeps owner _
    | true => exact bind_keeps _ _ (updatePhase_keeps index _) (fun _ => pure_keeps _)

variable {I : Type} {base : OracleSpec I}

private theorem prepare_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    KeepsN (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) (Auxiliary := Auxiliary) (source := source)
      setup index pending aborted packet) :=
  bind_keeps _ _ (updatePhase_keeps index _) (fun _ => readonly_keeps _
    (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.authentication_readonly setup) _))

private theorem afterAgreement_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect) :
    KeepsN (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement (n := n) (KemSK := KemSK)
      (Auxiliary := Auxiliary) setup wire index owner agreed) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement
  cases agreed with
  | fail error | div => exact abort_pure_keeps owner _
  | ok effect =>
    cases effect
    all_goals first
      | exact abort_pure_keeps owner _
      | apply bind_keeps _ _ (readonly_keeps _
          (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.record_readonly setup wire) _))
        intro opened
        cases opened with
        | fail error | div => exact abort_pure_keeps owner _
        | ok reply => cases reply with
          | Err previous => exact abort_pure_keeps owner _
          | Ok established => exact install_keeps index owner established

end Native

section Word
variable {n : Nat} {I KemSK E Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (restrict wordWorld frontend OnlyWorld Quiet)

private theorem restrict_query {Value : Type} (request : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (next : (PqxdhRecordLiftInterface.EnvEffects n).Range request → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next) allowed =
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query request) >>= fun reply => restrict (next reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

private theorem restrict_support {Value : Type} (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (value : Value)
    (present : value ∈ support (simulateQ (wordWorld (n := n) (source := source) (E := E) (KemSK := KemSK)) (restrict work allowed))) :
    value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure result =>
    have same : restrict (pure result : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) allowed = pure result := rfl
    rw [same, simulateQ_pure, mem_support_pure_iff] at present
    rw [present, mem_support_pure_iff]
  | query_bind query next ih =>
    rcases query with request | kemQuery
    · rw [restrict_query] at present
      simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at present
      obtain ⟨reply, _, rest⟩ := present
      simp only [mem_support_bind_iff]
      exact ⟨reply, by simp, ih reply _ rest⟩
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

private theorem frontend_keeps {Value : Type} (work : M n KemSK source Auxiliary Value) (quiet : Quiet work) (law : KeepsN work) :
    KeepsN (frontend (E := E) work quiet) := by
  intro owners environment result supported
  exact law owners environment result (restrict_support _ _ result supported)

private theorem choice_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    KeepsN (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime reply) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice
  cases reply with
  | fail error | div => exact frontend_keeps _ _ (abort_pure_keeps owner _)
  | ok result => cases result with
    | Err previous =>
      cases previous with
      | Rejected _ => exact frontend_keeps _ _ (restored_keeps index owner _)
      | Aborted _ => exact frontend_keeps _ _ (abort_pure_keeps owner _)
    | Ok authenticated =>
      intro owners environment final supported
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication, StateT.run,
        mem_support_bind_iff] at supported
      obtain ⟨agreed, _, continued⟩ := supported
      exact frontend_keeps _ _ (afterAgreement_keeps setup wire index owner _) owners agreed.2 final continued

/-- The candidate-free Word Beacon Finish body keeps the ordered owner KEM public keys on every owner, phase, authentication, agreement, opening, installation and abort branch, for every oracle reply. -/
theorem finish_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    KeepsN (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) (Auxiliary := Auxiliary)
      (source := source) setup wire index packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish
  apply get_keeps
  intro owners
  split
  · exact pure_keeps _
  · split
    · split
      · exact pure_keeps _
      · exact pure_keeps _
      · exact bind_keeps _ _ (frontend_keeps _ _ (prepare_keeps setup index _ _ packet))
          (fun reply => choice_keeps setup wire index _ _ reply)
    · exact pure_keeps _

end Word

#guard_full_output_values root_model_keys includes [RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys]
#guard_full_output_values root_model_create includes [RegistrationNativeSecretWordKemEarlyKeys.create_reserved,
  RegistrationNativeSecretWordKemEarlyBirth.create_step]
#guard_full_output_values root_model_beacons includes [ambient_beacons,
  RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.PoolPrefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.PoolPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_keys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.afterAmbientBeacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.afterAmbientBeacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.afterWordBeacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.afterWordBeacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ambient_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ambient_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.KeepsN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.KeepsN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.finish_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.finish_keeps
