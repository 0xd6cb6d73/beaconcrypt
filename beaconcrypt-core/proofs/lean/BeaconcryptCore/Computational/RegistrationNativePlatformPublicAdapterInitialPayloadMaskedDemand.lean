-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice
import BeaconcryptCore.Computational.RegistrationNativeSelectiveHiddenService
/-! The actual candidate-selective eager material service keeps preparation flags, full-input aliases, allocation, demands and the nonselected108 cache. Its executable state has no material44 table or selected initial key. Only slot/nonce12 leaves its selected branch. This is a source compiler, not a secrecy or nonce-freshness premise. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice mask)
open PqxdhDeploymentHiddenLayout (Material)
variable {n : Nat}
attribute [local irreducible] PqxdhServerAuthKeySchedule.fromRoot RegistrationNativeRelatedRoot.nativeRoot

structure State (n : Nat) where
  prepared : Message → Bool
  slots : Pqxdh.Bytes → Option (Slot n)
  next : Nat
  demands : Nat
  known : RegistrationNativeSelectiveHiddenService.KnownOracle.QueryCache

def initial : State n := ⟨fun _ => false, fun _ => none, 0, 0, ∅⟩

def project (before : RegistrationNativeSelectiveHiddenService.State n) : State n :=
  ⟨before.1.prepared, before.1.slots, before.1.next, before.1.demands, before.2⟩

def embed (materials : Slot n → Material) (before : State n) : RegistrationNativeSelectiveHiddenService.State n :=
  (⟨before.prepared, before.slots, before.next, before.demands, ⟨fun slot => some (materials slot)⟩⟩, before.known)

def reserve (bytes : Pqxdh.Bytes) (before : State n) : Option (Slot n) × State n :=
  match before.slots bytes with
  | some slot => (some slot, before)
  | none => if room : before.next < n then
      let slot : Slot n := ⟨before.next, room⟩
      (some slot, { before with slots := Function.update before.slots bytes (some slot), next := before.next + 1 })
    else (none, before)

def prepare (input : Message → Option Pqxdh.Bytes) (message : Message) :
    StateT (State n) (OracleComp (EnvEffects n)) (Option Message) := fun before =>
  pure ((input message).map fun _ => message,
    { before with prepared := Function.update before.prepared message (input message).isSome })

noncomputable def known (bytes : Pqxdh.Bytes) :
    StateT (State n) (OracleComp (EnvEffects n)) PqxdhServerAuthKeySchedule.Output := fun before =>
  match before.known bytes with
  | some output => pure (output, before)
  | none => (fun output => (output, { before with known := before.known.cacheQuery bytes output })) <$>
      simulateQ RegistrationNativeHiddenService.coins ($ᵗ PqxdhServerAuthKeySchedule.Output)

noncomputable def demand (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : Slot n → CtxRomAuth.CtxNonce) (message : Message) :
    StateT (State n) (OracleComp (EnvEffects n)) (Option (Choice n)) := fun before =>
  let counted := { before with demands := before.demands + 1 }
  if before.prepared message then
    match input message with
    | none => pure (none, counted)
    | some bytes =>
        if inside bytes && !(RegistrationNativeSelectiveHiddenService.selected inside candidate bytes) then
          (fun result => (some (.known result.1), result.2)) <$> (known bytes).run counted
        else if RegistrationNativeSelectiveHiddenService.selected inside candidate bytes then
          let assigned := reserve bytes counted
          pure (assigned.1.map (fun slot => .hidden ⟨slot, nonces slot⟩), assigned.2)
        else pure (some (.known (PqxdhServerAuthKeySchedule.fromRoot source
          (RegistrationNativeRelatedRoot.nativeRoot source bytes))), counted)
  else pure (none, counted)

/-- Literal eager source demand hides precisely the selected candidate inputs and retains every source refusal and known-cache operation. -/
theorem demand_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (materials : Slot n → Material) (message : Message) (before : State n) :
    (fun result => (result.1.map mask, project result.2)) <$>
      (RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run (embed materials before) =
      (demand source input inside candidate (fun slot => (materials slot).2) message).run before := by
  cases prepared : before.prepared message with
  | false =>
    simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
      RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
      Bool.false_eq_true, ite_false, map_pure, Option.map_none]
  | true =>
    cases realized : input message with
    | none =>
      simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
        RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
        ite_true, realized, map_pure, Option.map_none]
    | some bytes =>
      cases other : inside bytes && !(RegistrationNativeSelectiveHiddenService.selected inside candidate bytes) with
      | true =>
        cases cached : before.known bytes <;>
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.known,
            demand, known, embed, project, prepared, StateT.run, ite_true, realized, other,
            cached, Functor.map_map, map_pure, Option.map_some,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
      | false =>
        cases chosen : RegistrationNativeSelectiveHiddenService.selected inside candidate bytes with
        | false =>
          have outside : inside bytes = false := by
            simpa only [chosen, Bool.not_false, Bool.and_true] using other
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
            RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
            ite_true, realized, chosen, outside, Bool.false_and, Bool.false_eq_true, ite_false,
            map_pure, Option.map_some, RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
        | true =>
          cases found : before.slots bytes with
          | some slot =>
            simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
              RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
              ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
              RegistrationNativeHiddenService.reserve, reserve, found, RegistrationNativeHiddenService.material,
              map_pure, Option.map_some, RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
          | none =>
            by_cases room : before.next < n
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room,
                dite_true, RegistrationNativeHiddenService.material, map_pure, Option.map_some,
                RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, project, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room, dite_false,
                map_pure, Option.map_none]

/-- The completed private material cache remains literally present only on the source side through every demand branch. -/
theorem demand_full (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (materials : Slot n → Material) (message : Message) (before : State n) :
    (fun result => (result.1.map mask, result.2)) <$>
      (RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run (embed materials before) =
      Prod.map id (embed materials) <$>
        (demand source input inside candidate (fun slot => (materials slot).2) message).run before := by
  cases prepared : before.prepared message with
  | false =>
    simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
      RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
      Bool.false_eq_true, ite_false, map_pure, Option.map_none]
  | true =>
    cases realized : input message with
    | none =>
      simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
        RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
        ite_true, realized, map_pure, Option.map_none]
    | some bytes =>
      cases other : inside bytes && !(RegistrationNativeSelectiveHiddenService.selected inside candidate bytes) with
      | true =>
        cases cached : before.known bytes <;>
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.known,
            demand, known, embed, Prod.map_def, id_eq, prepared, StateT.run, ite_true, realized, other,
            cached, Functor.map_map, map_pure, Option.map_some,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
      | false =>
        cases chosen : RegistrationNativeSelectiveHiddenService.selected inside candidate bytes with
        | false =>
          have outside : inside bytes = false := by
            simpa only [chosen, Bool.not_false, Bool.and_true] using other
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
            RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
            ite_true, realized, chosen, outside, Bool.false_and, Bool.false_eq_true, ite_false,
            map_pure, Option.map_some, RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
        | true =>
          cases found : before.slots bytes with
          | some slot =>
            simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
              RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
              ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
              RegistrationNativeHiddenService.reserve, reserve, found, RegistrationNativeHiddenService.material,
              map_pure, Option.map_some, RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
          | none =>
            by_cases room : before.next < n
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room,
                dite_true, RegistrationNativeHiddenService.material, map_pure, Option.map_some,
                RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask]
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, Prod.map_def, id_eq, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room, dite_false,
                map_pure, Option.map_none]

/-- Completing or replacing the omitted material table does not change any executable state coordinate. -/
theorem project_embed (materials : Slot n → Material) (before : State n) : project (embed materials before) = before := rfl

/-- The literal preparation callback records the same descriptor flag and never reads the completed material cache. -/
theorem prepare_source (input : Message → Option Pqxdh.Bytes) (message : Message)
    (materials : Slot n → Material) (before : State n) :
    Prod.map id project <$>
      (RegistrationNativeSelectiveHiddenService.prepare input message).run (embed materials before) =
      (prepare input message).run before := by
  simp only [RegistrationNativeSelectiveHiddenService.prepare, RegistrationNativeSelectiveHiddenService.onHidden,
    RegistrationNativeHiddenService.prepare, prepare, StateT.run, embed, project, map_pure, Prod.map_def, id_eq]

theorem prepare_full (input : Message → Option Pqxdh.Bytes) (message : Message)
    (materials : Slot n → Material) (before : State n) :
    (RegistrationNativeSelectiveHiddenService.prepare input message).run (embed materials before) =
      Prod.map id (embed materials) <$> (prepare input message).run before := by
  simp only [RegistrationNativeSelectiveHiddenService.prepare, RegistrationNativeSelectiveHiddenService.onHidden,
    RegistrationNativeHiddenService.prepare, prepare, StateT.run, embed, map_pure, Prod.map_def, id_eq]

/-- Different descriptor spellings with the same actual full input use the same demand and slot/nonce once both actual preparations succeeded. -/
theorem demand_alias (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (left right : Message) (before : State n) (leftPrepared : before.prepared left = true)
    (rightPrepared : before.prepared right = true) (same : input left = input right) :
    (demand source input inside candidate nonces left).run before =
      (demand source input inside candidate nonces right).run before := by
  simp only [demand, StateT.run, leftPrepared, rightPrepared, ite_true, same]

/-- Unprepared descriptors keep the actual counted refusal and do not ask any material, coin or hash oracle. -/
theorem demand_unprepared (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (message : Message) (before : State n) (missing : before.prepared message = false) :
    (demand source input inside candidate nonces message).run before = pure (none, { before with demands := before.demands + 1 }) := by
  simp only [demand, StateT.run, missing, Bool.false_eq_true, ite_false]

/-- Replacing every hidden initial key32 changes no actual masked demand observation or retained executable state; nonce12 and aliases remain literal. -/
theorem key_erasure (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (first second : Slot n → CtxRomAuth.CtxKey)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (message : Message) (before : State n) :
    (fun result => (result.1.map mask, project result.2)) <$>
      (RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run
        (embed (fun slot => (first slot, nonces slot)) before) =
      (fun result => (result.1.map mask, project result.2)) <$>
        (RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run
          (embed (fun slot => (second slot, nonces slot)) before) :=
  (demand_source source input inside candidate (fun slot => (first slot, nonces slot)) message before).trans
    (demand_source source input inside candidate (fun slot => (second slot, nonces slot)) message before).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.project_embed' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.project_embed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_unprepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_unprepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.key_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.key_erasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare_full
