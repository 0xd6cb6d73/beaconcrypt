-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowBypass
/-! Per-low-query commutation of the route-A' World client: the record sends.

The World client sends Server and Beacon records straight to the shared guarded World, addressed by the native owner index, and gates the two ordinary sends by the platform frame reservation (`RegistrationNativePlatformGatedNativeEntropy.post`) on the environment's platform coordinate (`LaterDisclosureEnvironment.reserveA`). The archival callback (`LaterDisclosureEntryCallbacksQuiet.recordCore`) looks the owner up in its Beacon owner table, addresses the World by the stored `worldOwner`, runs the ordinary guarded World with the same reservation inside (`RegistrationNativePlatformOrdinaryWorld.guarded`, which is the guarded World followed by the same terminal gate: `RegistrationNativePlatformOrdinaryLower.actual_query`), and resets only the private uniform counter. When the owner table is aligned with the World owners (`OwnersAligned`: same length and every stored owner records its own index), both address the same World owner, and a missing owner is absent from the World as well, which answers an absent owner without any change. The World's reservation coins are World coins, visible only in the private counters that the analysis projection forgets.

The module proves the analysis-projected agreement of the two record sends (`server_commute`, `beacon_commute`, and the raw variants), the input congruence of the archival record callbacks (from the existing counter-erasure lemmas `RegistrationNativeWorldViewRecords.guarded_input` and `RegistrationNativeKemWorldRecordUniform.guarded_input`), and the resulting view equations for the four native record commands (`send_commute`). Raw sends need the native scope premise `RegistrationNativePlatformPublicAdapterLedgerScope.Allowed` (the raw bytes are representable), which the Codex first program establishes for every query it issues (`LedgerScope.full`): an oversized raw byte string is refused locally by the Codex lowering but would reach the World on the World-client side. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env EnvM Placed OwnersAligned withWorld worldOf zoom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskJ maskE maskW JointA jointA
  jointRunA codexRun jointRun joint Step Input)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- A state-transformer bind applied to a state. -/
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m] (work : StateT S m X) (next : X → StateT S m Y)
    (before : S) : (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

/-- A state-transformer lift applied to a state. -/
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = work >>= fun value => pure (value, before) := rfl

/-- The ordinary terminal publication gate applied to a World and a platform. -/
private theorem after_apply (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)) (w : World n) (p : P) :
    RegistrationNativePlatformOrdinaryWorldRouting.after reserveFrame work w p =
      work.run w >>= fun r => (fun g => ((g.1, r.2), g.2)) <$>
        (RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length)
          r.1).run p := by
  simp only [RegistrationNativePlatformOrdinaryWorldRouting.after, RegistrationNativePlatformOrdinaryWorld.liftWorld, bind_apply,
    lift_apply, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  rfl

/-- The guarded World is input-congruent for the analysis projection of the World: its projected outcome depends only on the projected World. -/
theorem worldImpl_input {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (w : World n) :
    Prod.map id maskW <$> (worldImpl setup codec route query).run (maskW w) =
      Prod.map id maskW <$> (worldImpl setup codec route query).run w := by
  show Prod.map id maskW <$> (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run
      (maskW w) = Prod.map id maskW <$> (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run w
  have projected := RegistrationNativeWorldViewRecords.guarded_input setup (CborRawCanonicalBuild.canonical codec) route query
    (RegistrationNativeKemWorldUniform.mask w)
  have masked := RegistrationNativeKemWorldRecordUniform.guarded_input setup (CborRawCanonicalBuild.canonical codec) route query w
  calc _ = Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$>
          (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run
            (RegistrationNativeWorldView.project (RegistrationNativeKemWorldUniform.mask w))) := by
        rw [Functor.map_map]
        rfl
    _ = Prod.map id RegistrationNativeWorldView.project <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run
            (RegistrationNativeKemWorldUniform.mask w)) := by
        rw [← projected, Functor.map_map, Functor.map_map]
        rfl
    _ = _ := by
        rw [← masked, Functor.map_map]
        rfl

/-- Platform reservations of the environment act on its platform coordinate (`LaterDisclosureEnvironment.reserveA`), so the terminal gate does too. -/
theorem gate_reserveA {Output : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (size : Output → Nat)
    (reply : Option Output) (a : EA n mlSource KemSK P) :
    (RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
      size reply).run a =
      (fun r => (r.1, { a with entry := { a.entry with platform := r.2 } })) <$>
        (RegistrationNativePlatformOrdinaryGate.gate reserveFrame size reply).run a.entry.platform := by
  cases reply with
  | none => rfl
  | some value =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA_run, bind_map_left, map_bind]
      apply bind_congr
      intro result
      cases result.1 <;> rfl

/-- Reservation coins sent to the World through the coin lift are World coins: the analysis projection of the World forgets them. -/
theorem closed_mask {Reader Response α : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : ProbComp α) (w : World n) :
    Prod.map id maskW <$> (simulateQ (worldImpl setup codec route) (simulateQ PqxdhRecordLiftInterface.coinLift work)).run w =
      (fun value => (value, maskW w)) <$> work := by
  have lifted : simulateQ (PqxdhRecordLiftInterface.coinLift (n := n)) work =
      simulateQ PqxdhRecordLiftInterface.effectLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work) := by
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
    rw [← QueryImpl.simulateQ_compose]
    congr 1
  rw [lifted, worldImpl_lift]
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_mask work w

section Gated
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The archival form of a gated record send on the entry state: the World send at the entry's record World, then the terminal platform gate; the record World is written back with the native uniform mask. -/
noncomputable def gatedCodex (send : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)) (e : State n mlSource KemSK P) :
    ProbComp (Option RawCtxSourceSend.Encrypted × State n mlSource KemSK P) :=
  send.run (worldOf e) >>= fun r => (fun g => (g.1, { e with
    world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (r.2, e.world.world.2) }
    platform := g.2 })) <$>
    (RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run
      e.platform

/-- The archival form of a raw record receive on the entry state: the World receive at the entry's record World, written back with the native uniform mask. -/
noncomputable def rawCodex {R : Type} (receive : StateT (World n) ProbComp R) (e : State n mlSource KemSK P) :
    ProbComp (R × State n mlSource KemSK P) :=
  (fun r => (r.1, { e with
    world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (r.2, e.world.world.2) } })) <$>
    receive.run (worldOf e)

/-- The analysis projection of an archival record write-back depends on the written World only through its analysis projection. -/
theorem writeBack_mask (e : State n mlSource KemSK P) (w : World n) (p : P) :
    maskE { e with
      world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (maskW w, e.world.world.2) }
      platform := p } =
    maskE { e with
      world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (w, e.world.world.2) }
      platform := p } := by
  simp only [maskE, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_idem]

/-- A gated archival send is input-congruent whenever the World send is. -/
theorem gated_input (send : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted))
    (sendInput : ∀ w, Prod.map id maskW <$> send.run (maskW w) = Prod.map id maskW <$> send.run w) (e : State n mlSource KemSK P) :
    (fun r => (r.1, maskE r.2)) <$> gatedCodex reserveFrame send (maskE e) = (fun r => (r.1, maskE r.2)) <$> gatedCodex reserveFrame send e := by
  let post : Option RawCtxSourceSend.Encrypted × World n → ProbComp (Option RawCtxSourceSend.Encrypted × State n mlSource KemSK P) :=
    fun r => (fun g => (g.1, maskE { e with
      world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (r.2, e.world.world.2) }
      platform := g.2 })) <$>
      (RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run
        e.platform
  have factor : ∀ r : Option RawCtxSourceSend.Encrypted × World n, post (Prod.map id maskW r) = post r := by
    intro r
    simp only [post, Prod.map, id_eq, writeBack_mask]
  calc _ = (Prod.map id maskW <$> send.run (maskW (worldOf e))) >>= post := by
        simp only [gatedCodex, map_bind, Functor.map_map, bind_map_left, factor]
        rfl
    _ = (Prod.map id maskW <$> send.run (worldOf e)) >>= post := by rw [sendInput]
    _ = _ := by
        simp only [gatedCodex, map_bind, Functor.map_map, bind_map_left, factor]
        rfl

/-- A raw archival receive is input-congruent whenever the World receive is. -/
theorem raw_input {R : Type} (receive : StateT (World n) ProbComp R)
    (receiveInput : ∀ w, Prod.map id maskW <$> receive.run (maskW w) = Prod.map id maskW <$> receive.run w) (e : State n mlSource KemSK P) :
    (fun r => (r.1, maskE r.2)) <$> rawCodex receive (maskE e) = (fun r => (r.1, maskE r.2)) <$> rawCodex receive e := by
  let post : R × World n → R × State n mlSource KemSK P := fun r => (r.1, maskE { e with
    world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with world := (r.2, e.world.world.2) }
    platform := e.platform })
  have factor : ∀ r : R × World n, post (Prod.map id maskW r) = post r := by
    intro r
    simp only [post, Prod.map, id_eq, writeBack_mask]
  calc _ = post <$> (Prod.map id maskW <$> receive.run (maskW (worldOf e))) := by
        simp only [rawCodex, Functor.map_map]
        congr 1
        funext r
        exact (factor r).symm
    _ = post <$> (Prod.map id maskW <$> receive.run (worldOf e)) := by rw [receiveInput]
    _ = _ := by
        simp only [rawCodex, Functor.map_map]
        congr 1
        funext r
        exact factor r

end Gated

section Send
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- A native Server send of the World client: the World send, then the platform publication gate with its coins as World coins. -/
theorem jointLow_serverSend (keyId : U64) (bytes : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr (.serverSend keyId bytes))).run (a, w) =
      (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inl (bytes, keyId)))))).run w >>= fun r =>
        (fun g => (g.1.1, (g.1.2, g.2))) <$> (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
          (simulateQ PqxdhRecordLiftInterface.coinLift ((RegistrationNativePlatformOrdinaryGate.gate
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
            (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2 := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, StateT.run, bind_apply, lift_apply, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_spec_query, map_bind]
  rfl

omit primitive in
/-- The gated part of a World-client send, seen through the analysis projection: the reservation coins vanish and the platform coordinate is the gate's. -/
theorem gated_mask (reply : Option RawCtxSourceSend.Encrypted) (a : EA n mlSource KemSK P) (w : World n) :
    Prod.map id (maskJ ∘ jointA) <$> ((fun g => (g.1.1, (g.1.2, g.2))) <$>
      (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route) (simulateQ PqxdhRecordLiftInterface.coinLift
        ((RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply).run a))).run w) =
      (fun g => (g.1, maskJ (jointA ({ a with entry := { a.entry with platform := g.2 } }, w)))) <$>
        (RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length)
          reply).run a.entry.platform := by
  rw [gate_reserveA]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  have masked := closed_mask setup (RegistrationNativeWire.ledgerCodec wire) route
    ((RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length)
      reply).run a.entry.platform) w
  calc _ = (fun g => (g.1.1, maskJ (jointA ({ a with entry := { a.entry with platform := g.1.2 } }, g.2)))) <$>
        (Prod.map id maskW <$> (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
          (simulateQ PqxdhRecordLiftInterface.coinLift ((RegistrationNativePlatformOrdinaryGate.gate reserveFrame
            (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply).run a.entry.platform))).run w) := by
        rw [Functor.map_map]
        congr 1
        funext g
        show (g.1.1, maskJ (joint ({ a.entry with platform := g.1.2 }, g.2))) =
          (g.1.1, maskJ (joint ({ a.entry with platform := g.1.2 }, maskW g.2)))
        rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_joint]
    _ = _ := by
        rw [masked, Functor.map_map]
        congr 1
        funext g
        show (g.1, maskJ (joint ({ a.entry with platform := g.2 }, maskW w))) =
          (g.1, maskJ (joint ({ a.entry with platform := g.2 }, w)))
        rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_joint]

/-- A quiet archival callback under the lazy entry table is its root-free local run; the cache is untouched. -/
theorem codex_quiet_run (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (x : State n mlSource KemSK P × EntryCache) :
    (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper exposed query)).run x =
      (fun r => (r.1, (r.2, x.2))) <$> (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal setup checks
        representation created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer query
        rootFree).run x.1 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_quiet (n := n) setup checks representation created
    selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
    reserveRegistration reservePeer erased helper exposed query rootFree]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (OracleComp.liftComp
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer query rootFree).run x.1) EntrySpec)).run x.2 = _
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift, Functor.map_map]


omit primitive in
/-- The archival Server record send on the entry state is the gated archival form of the guarded World send. -/
theorem record_server_run (keyId : U64) (bytes : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inl (.inl (bytes, keyId))))).run e =
      gatedCodex reserveFrame (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inl (bytes, keyId)))))) e := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld, StateT.run]
  rw [RegistrationNativePlatformOrdinaryWorldGuarded.server, after_apply]
  simp only [map_bind, Functor.map_map]
  rfl

omit primitive in
/-- The archival Beacon record send on the entry state: the owner lookup in the Beacon table, then the gated archival form of the guarded World send to the stored World owner; a missing owner answers `none` with only the native uniform mask. -/
theorem record_beacon_run (owner : Nat) (bytes : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inr (owner, .inl bytes)))).run e =
      match e.beacons[owner]? with
      | none => pure (none, { e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal e.world })
      | some selected => gatedCodex reserveFrame
          (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inr (selected.worldOwner, .inl bytes))))) e := by
  cases found : e.beacons[owner]? with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore, StateT.run, found, map_pure]
      rfl
  | some selected =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore, StateT.run, found]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld, StateT.run]
      rw [RegistrationNativePlatformOrdinaryWorldGuarded.beacon, after_apply]
      simp only [map_bind, Functor.map_map]
      rfl

omit primitive in
/-- The archival raw Server receive on the entry state is the raw archival form of the guarded World receive. -/
theorem record_serverRaw_run (raw : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inl (.inr raw)))).run e =
      rawCodex (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inr raw))))) e := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld, StateT.run]
  rw [RegistrationNativePlatformOrdinaryLower.actual_query]
  simp only [RegistrationNativePlatformOrdinaryLower.terminal, RegistrationNativePlatformOrdinaryWorld.liftWorld, lift_apply,
    Functor.map_map, bind_pure_comp]
  rfl

omit primitive in
/-- The archival raw Beacon receive on the entry state: the owner lookup, then the raw archival form of the guarded World receive at the stored World owner; a missing owner answers the empty reply with only the native uniform mask. -/
theorem record_beaconRaw_run (owner : Nat) (raw : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inr (owner, .inr raw)))).run e =
      match e.beacons[owner]? with
      | none => pure (.None, { e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal e.world })
      | some selected => rawCodex
          (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inr (selected.worldOwner, .inr raw))))) e := by
  cases found : e.beacons[owner]? with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore, StateT.run, found, map_pure]
      rfl
  | some selected =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore, StateT.run, found]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld, StateT.run]
      rw [RegistrationNativePlatformOrdinaryLower.actual_query]
      simp only [RegistrationNativePlatformOrdinaryLower.terminal, RegistrationNativePlatformOrdinaryWorld.liftWorld, lift_apply,
        Functor.map_map, bind_pure_comp]
      rfl

/-- A native Beacon send of the World client: the World send to the native owner index, then the platform publication gate with its coins as World coins. -/
theorem jointLow_beaconSend (owner : Nat) (bytes : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr (.beaconSend owner bytes))).run (a, w) =
      (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inr (owner, .inl bytes))))).run w >>= fun r =>
        (fun g => (g.1.1, (g.1.2, g.2))) <$> (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
          (simulateQ PqxdhRecordLiftInterface.coinLift ((RegistrationNativePlatformOrdinaryGate.gate
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
            (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2 := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, StateT.run, bind_apply, lift_apply, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_spec_query, map_bind]
  rfl

/-- A native raw Server receive of the World client is the World receive; the environment state is untouched. -/
theorem jointLow_serverRaw (raw : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr (.serverRaw raw))).run (a, w) =
      (fun r => (r.1, (a, r.2))) <$> (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inr raw))))).run w := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, StateT.run, bind_apply, lift_apply, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_spec_query, map_eq_bind_pure_comp]
  rfl

/-- A native raw Beacon receive of the World client is the World receive at the native owner index; the environment state is untouched. -/
theorem jointLow_beaconRaw (owner : Nat) (raw : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr (.beaconRaw owner raw))).run (a, w) =
      (fun r => (r.1, (a, r.2))) <$>
        (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inr (owner, .inr raw))))).run w := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, StateT.run, bind_apply, lift_apply, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_spec_query, map_eq_bind_pure_comp]
  rfl

omit primitive in
/-- A gated World-client send changes only the platform coordinate of the environment: it is the gate's platform written into the environment state. -/
theorem gated_shape (send : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)) (a : EA n mlSource KemSK P) (w : World n) :
    (send.run w >>= fun r => (fun g => (g.1.1, (g.1.2, g.2))) <$>
      (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route) (simulateQ PqxdhRecordLiftInterface.coinLift
        ((RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2) =
      (fun r => (r.1, ({ a with entry := { a.entry with platform := r.2.1 } }, r.2.2))) <$>
        (send.run w >>= fun r => (fun g => (g.1.1, (g.1.2, g.2))) <$>
          (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route) (simulateQ PqxdhRecordLiftInterface.coinLift
            ((RegistrationNativePlatformOrdinaryGate.gate reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length)
              r.1).run a.entry.platform))).run r.2) := by
  rw [map_bind]
  refine bind_congr fun r => ?_
  rw [gate_reserveA]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

omit primitive in
/-- A World Beacon send to an owner index absent from the World answers `none` and leaves the World unchanged. -/
theorem world_absent_send {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat)
    (bytes : Pqxdh.Bytes) (w : World n) (absent : w.owners[owner]? = none) :
    (worldImpl setup codec route (.inr (.inr (.inr (owner, .inl bytes))))).run w = pure (none, w) := by
  simp only [worldImpl, CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, CborRecordWorldCursor.worldShell, absent,
    Option.bind_none, PqxdhRecordLiftWorld.handler, PqxdhRecordLiftWorld.beaconStep, StateT.run]
  rfl

omit primitive in
/-- A World raw Beacon receive at an owner index absent from the World answers the empty reply and leaves the World unchanged. -/
theorem world_absent_raw {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat)
    (raw : Pqxdh.Bytes) (w : World n) (absent : w.owners[owner]? = none) :
    (worldImpl setup codec route (.inr (.inr (.inr (owner, .inr raw))))).run w = pure (.None, w) := by
  simp only [worldImpl, CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler,
    PqxdhRecordLiftWorld.beaconStep, StateT.run, absent]
  rfl

omit primitive in
/-- A gated World-client send agrees with its archival form under the analysis projection. -/
theorem gated_commute (send : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)) (a : EA n mlSource KemSK P) (w : World n) :
    Prod.map id (maskJ ∘ jointA) <$> (send.run w >>= fun r => (fun g => (g.1.1, (g.1.2, g.2))) <$>
      (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route) (simulateQ PqxdhRecordLiftInterface.coinLift
        ((RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2) =
      (fun r => (r.1, maskJ (r.2, OracleSpec.QueryCache.ofFn a.entry.entries))) <$> gatedCodex reserveFrame send (withWorld a.entry w) := by
  rw [map_bind]
  simp only [gatedCodex, map_bind]
  refine bind_congr fun r => ?_
  rw [gated_mask, Functor.map_map]
  rfl

omit primitive in
/-- A raw World-client receive agrees with its archival form under the analysis projection. -/
theorem raw_commute {R : Type} (receive : StateT (World n) ProbComp R) (a : EA n mlSource KemSK P) (w : World n) :
    Prod.map id (maskJ ∘ jointA) <$> ((fun r => (r.1, (a, r.2))) <$> receive.run w) =
      (fun r => (r.1, maskJ (r.2, OracleSpec.QueryCache.ofFn a.entry.entries))) <$> rawCodex receive (withWorld a.entry w) := by
  simp only [rawCodex, Functor.map_map]
  rfl

end Send

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gate_reserveA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gate_reserveA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.closed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.closed_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gatedCodex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gatedCodex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.rawCodex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.rawCodex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.writeBack_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.writeBack_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_serverSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_serverSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_quiet_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_quiet_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_server_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_server_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_beacon_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_beacon_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_serverRaw_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_serverRaw_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_beaconRaw_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_beaconRaw_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_beaconSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_beaconSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_serverRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_serverRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_beaconRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_beaconRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.world_absent_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.world_absent_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.world_absent_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.world_absent_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_commute
