-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend
import BeaconcryptCore.Computational.RawCtxInterpretedArguments
/-! The actual handle-based receive/send programs normalize the original source primitive arguments without inspecting either protected chain. Material transport is reduced to per-input primitive equations; missing cached material and exact API metadata remain in the computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle)
open RawCtxInterpretedArguments (Input mapInput decrypted encrypted)
open RawCtxMaterialInterpretation (mapRefined)
variable {Material Value : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Source opening getters use only material, sequence and context; both chain payloads can remain unavailable. -/
noncomputable def arguments
    (pending : RawCtxInterpretedOpening.Opening Handle Handle Material RawCtxWholeOwner.OpenContext) :
    Option (Input Material RawCtxWholeOwner.OpenContext) :=
  RawCtxInterpretedArguments.openArguments (RawCtxChainInterpretation.mapOpeningChains
    (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)

/-- Argument extraction commutes with arbitrary material interpretation, including absent and mistagged cached slots. -/
theorem arguments_map (interpret : Material → Value)
    (pending : RawCtxInterpretedOpening.Opening Handle Handle Material RawCtxWholeOwner.OpenContext) :
    arguments (RawCtxInterpretedOpening.mapOpening interpret pending) =
      (arguments pending).map (mapInput interpret) := by
  have commute : RawCtxChainInterpretation.mapOpeningChains
      (fun _ : Handle => RawCtxSelectedChain.unusedChain) (fun _ : Handle => RawCtxSelectedChain.unusedChain)
      (RawCtxInterpretedOpening.mapOpening interpret pending) =
      RawCtxInterpretedOpening.mapOpening interpret (RawCtxChainInterpretation.mapOpeningChains
        (fun _ : Handle => RawCtxSelectedChain.unusedChain) (fun _ : Handle => RawCtxSelectedChain.unusedChain) pending) := by
    rcases pending with ⟨entry, context, prepared⟩
    cases prepared <;> rfl
  simp only [arguments, commute, RawCtxInterpretedArguments.openArguments_map]

noncomputable def receiveLabels
    (derive : Handle → m (Handle × Material))
    (opening : Input Material RawCtxWholeOwner.OpenContext → m (Option Pqxdh.Bytes)) :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Handle Handle Material RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) m
  | .inl handle => derive handle
  | .inr pending => match arguments pending with
      | none => pure .None
      | some input => do
          let reply ← opening input
          pure (RawCtxOwnerResult.mapReply (decrypted input) reply)

noncomputable def sendLabels
    (derive : Handle → m (Handle × Material))
    (sealing : Input Material RawCtxSourceSend.SealContext → m (Option Pqxdh.Bytes)) :
    QueryImpl (RawCtxChainSend.SendSpec Handle Handle Material RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) m
  | .inl handle => derive handle
  | .inr pending => do
      let input : Input Material RawCtxSourceSend.SealContext := ⟨pending.material, pending.sequence, pending.context⟩
      let reply ← sealing input
      pure (reply.map (encrypted input))

omit [LawfulMonad m] in
/-- The complete original cached/future opening adapter follows from its actual primitive-input equation. -/
theorem opening_map (interpret : Material → Value)
    (derive : Handle → m (Handle × Material)) (deriveValue : Handle → m (Handle × Value))
    (opening : Input Material RawCtxWholeOwner.OpenContext → m (Option Pqxdh.Bytes))
    (openingValue : Input Value RawCtxWholeOwner.OpenContext → m (Option Pqxdh.Bytes))
    (compatible : ∀ input, openingValue (mapInput interpret input) = opening input)
    (pending : RawCtxInterpretedOpening.Opening Handle Handle Material RawCtxWholeOwner.OpenContext) :
    receiveLabels deriveValue openingValue (.inr (RawCtxInterpretedOpening.mapOpening interpret pending)) =
      receiveLabels derive opening (.inr pending) := by
  simp only [receiveLabels, arguments_map]
  cases found : arguments pending with
  | none => rfl
  | some input =>
    change (do let reply ← openingValue (mapInput interpret input)
               pure (RawCtxOwnerResult.mapReply (decrypted (mapInput interpret input)) reply)) = _
    rw [compatible input]
    rfl

omit [LawfulMonad m] in
/-- The complete send adapter retains exact source target/sequence metadata and every optional writer outcome. -/
theorem sealing_map (interpret : Material → Value)
    (derive : Handle → m (Handle × Material)) (deriveValue : Handle → m (Handle × Value))
    (sealing : Input Material RawCtxSourceSend.SealContext → m (Option Pqxdh.Bytes))
    (sealingValue : Input Value RawCtxSourceSend.SealContext → m (Option Pqxdh.Bytes))
    (compatible : ∀ input, sealingValue (mapInput interpret input) = sealing input)
    (pending : RawCtxChainSend.Seal Handle Handle Material RawCtxSourceSend.SealContext) :
    sendLabels deriveValue sealingValue (.inr (RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapSeal interpret pending)) =
      sendLabels derive sealing (.inr pending) := by
  simp only [sendLabels, RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapSeal]
  change (do let reply ← sealingValue (mapInput interpret ⟨pending.material, pending.sequence, pending.context⟩)
             pure (reply.map (encrypted ⟨interpret pending.material, pending.sequence, pending.context⟩))) = _
  rw [compatible]
  rfl

/-- The whole actual receive controller retains source admission, all skip iterations, optional publication and full callback effects. -/
theorem receive_map (interpret : Material → Value)
    (derive : Handle → m (Handle × Material)) (deriveValue : Handle → m (Handle × Value))
    (opening : Input Material RawCtxWholeOwner.OpenContext → m (Option Pqxdh.Bytes))
    (openingValue : Input Value RawCtxWholeOwner.OpenContext → m (Option Pqxdh.Bytes))
    (kdf : ∀ handle, deriveValue handle = (fun reply => (reply.1, interpret reply.2)) <$> derive handle)
    (compatible : ∀ input, openingValue (mapInput interpret input) = opening input)
    (kernel : RefinedRatchet Handle Handle Material) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveLabels deriveValue openingValue)
      (RawCtxChainReceive.execute (mapRefined interpret kernel) sequence context) =
      (fun result => (mapRefined interpret result.1, result.2)) <$>
        simulateQ (receiveLabels derive opening) (RawCtxChainReceive.execute kernel sequence context) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.execute_map interpret _ _ kdf
    (opening_map interpret derive deriveValue opening openingValue compatible) kernel sequence context

/-- The whole actual send controller retains exhaustion and failed-seal advancement with exact primitive arguments. -/
theorem send_map (interpret : Material → Value)
    (derive : Handle → m (Handle × Material)) (deriveValue : Handle → m (Handle × Value))
    (sealing : Input Material RawCtxSourceSend.SealContext → m (Option Pqxdh.Bytes))
    (sealingValue : Input Value RawCtxSourceSend.SealContext → m (Option Pqxdh.Bytes))
    (kdf : ∀ handle, deriveValue handle = (fun reply => (reply.1, interpret reply.2)) <$> derive handle)
    (compatible : ∀ input, sealingValue (mapInput interpret input) = sealing input)
    (kernel : RefinedRatchet Handle Handle Material) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendLabels deriveValue sealingValue)
      (RawCtxChainSend.execute (mapRefined interpret kernel) context) =
      (fun result => (mapRefined interpret result.1, result.2)) <$>
        simulateQ (sendLabels derive sealing) (RawCtxChainSend.execute kernel context) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.execute_map interpret _ _ kdf
    (sealing_map interpret derive deriveValue sealing sealingValue compatible) kernel context

#guard_full_output_values receive_map includes [RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.execute_map, opening_map, arguments_map]
#guard_full_output_values send_map includes [RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.execute_map, sealing_map]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.arguments

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.arguments_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.arguments_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.receiveLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.receiveLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.sendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.sendLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.opening_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.opening_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.sealing_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.sealing_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.receive_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.receive_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.send_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.send_map
