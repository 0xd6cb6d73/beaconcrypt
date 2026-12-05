-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor

/-! The concrete public client is factored into its four literal source callbacks. The compiler equality preserves every callback outcome and full private monitor. Positive initialized eligibility still requires composing the actual callback support facts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec OrdinarySpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLowClient (Low)
variable {A : Type}

noncomputable def lower (wire : RegistrationNativeWire.Wire) : QueryImpl Low (OracleComp RegistrationNativeRawAdapter.TypedSpec) :=
  RegistrationNativeRawAdapter.adapter wire ∘ₛ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter

noncomputable def ordinary (wire : RegistrationNativeWire.Wire) (query : OrdinarySpec.Domain) :
    StateT Monitor (OracleComp RegistrationNativeRawAdapter.TypedSpec) (OrdinarySpec.Range query) := fun before =>
  simulateQ (lower wire) ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary query).run before)

noncomputable def challenge (wire : RegistrationNativeWire.Wire) (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT Monitor (OracleComp RegistrationNativeRawAdapter.TypedSpec) (Option PqxdhServerRegistrationPublication.Response) := fun before =>
  simulateQ (lower wire) ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge bit session left right).run before)

noncomputable def handler (wire : RegistrationNativeWire.Wire) (bit : Bool) :
    QueryImpl Spec (StateT Monitor (OracleComp RegistrationNativeRawAdapter.TypedSpec))
  | .inl query => ordinary wire query
  | .inr (.build session left right) => challenge wire bit session left right

/-- The same full adaptive source parser tree is obtained by interpreting the public monitor one callback at a time. -/
theorem compile (wire : RegistrationNativeWire.Wire) (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    RegistrationNativeRawAdapter.compile wire
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit work before) =
      (simulateQ (handler wire bit) work).run before := by
  unfold RegistrationNativeRawAdapter.compile RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core
  rw [← QueryImpl.simulateQ_compose]
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile,
      simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind]
    have first : simulateQ (RegistrationNativeRawAdapter.adapter wire ∘ₛ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.handler bit query).run before) =
        (handler wire bit query).run before := by cases query <;> rfl
    rw [first]
    apply bind_congr
    intro result
    exact ih result.1 result.2

noncomputable def publicClient (edPin mlPin : Slice U8) (keyId : U64) : OracleComp Spec Bool := do
  let created ← Spec.query (.inl (.inr (.create edPin mlPin keyId)))
  match created with
  | none => pure false
  | some owner =>
    let bundled ← Spec.query (.inl (.inr (.bundle owner)))
    match bundled with
    | none => pure false
    | some raw =>
      if fits : raw.length ≤ Usize.max then
        let accepted ← Spec.query (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))))
        match accepted with
        | none => pure false
        | some session =>
          let _ ← Spec.query (.inr (.build session
            RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left
            RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.right))
          pure true
      else pure false

private theorem client_public (publication : RegistrationNativeExperiment.Public) :
    RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication =
      publicClient (array 32#usize publication.identity.ed25519).to_slice
        publication.mldsaPublic.to_slice publication.serverKeyId := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publicClient
  apply bind_congr
  intro created
  cases created with
  | none => rfl
  | some owner =>
    apply bind_congr
    intro bundled
    cases bundled with
    | none => rfl
    | some raw =>
      dsimp only
      by_cases fits : raw.length ≤ Usize.max
      · simp only [dite_eq_left fits]
        apply bind_congr
        intro accepted
        cases accepted <;> rfl
      · simp only [dite_eq_right fits]

noncomputable def program (wire : RegistrationNativeWire.Wire) (bit : Bool)
    (edPin mlPin : Slice U8) (keyId : U64) : OracleComp RegistrationNativeRawAdapter.TypedSpec (Bool × Monitor) := (do
      let (created, monitor) ← (ordinary wire (.inr (.create
        edPin mlPin keyId))).run {}
      match created with
      | none => pure (false, monitor)
      | some owner =>
        let (bundled, monitor) ← (ordinary wire (.inr (.bundle owner))).run monitor
        match bundled with
        | none => pure (false, monitor)
        | some raw =>
          if fits : raw.length ≤ Usize.max then
            let (accepted, monitor) ← (ordinary wire (.inr (.accept
              (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))).run monitor
            match accepted with
            | none => pure (false, monitor)
            | some session =>
              let (_, monitor) ← (challenge wire bit session
                RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left
                RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.right).run monitor
              pure (true, monitor)
          else pure (false, monitor))

/-- The source parser controller has exactly the four returned-reply branches of the public client. -/
theorem public_client (wire : RegistrationNativeWire.Wire) (bit : Bool) (edPin mlPin : Slice U8) (keyId : U64) :
    RegistrationNativeRawAdapter.compile wire
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit
        (publicClient edPin mlPin keyId) {}) = program wire bit edPin mlPin keyId := by
  rw [compile]
  unfold publicClient program
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, handler]
  apply bind_congr
  intro created
  rcases created with ⟨created, monitor⟩
  cases created with
  | none => rfl
  | some owner =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, handler]
    apply bind_congr
    intro bundled
    rcases bundled with ⟨bundled, monitor⟩
    cases bundled with
    | none => rfl
    | some raw =>
      dsimp only
      by_cases fits : raw.length ≤ Usize.max
      · simp only [dite_eq_left fits, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, handler]
        apply bind_congr
        intro accepted
        rcases accepted with ⟨accepted, monitor⟩
        cases accepted with
        | none => rfl
        | some session =>
          simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
            StateT.run_bind, StateT.run_pure, handler]
          rfl
      · simp only [dite_eq_right fits, simulateQ_pure, StateT.run_pure]

/-- The actual control passes precisely its public startup pins to that same source parser tree. -/
theorem client (wire : RegistrationNativeWire.Wire) (bit : Bool) (publication : RegistrationNativeExperiment.Public) :
    RegistrationNativeRawAdapter.compile wire
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication) {}) =
      program wire bit (array 32#usize publication.identity.ed25519).to_slice publication.mldsaPublic.to_slice publication.serverKeyId := by
  exact (congrArg (fun work => RegistrationNativeRawAdapter.compile wire
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit work {}))
      (client_public publication)).trans (public_client wire bit _ _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.public_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.public_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.client
