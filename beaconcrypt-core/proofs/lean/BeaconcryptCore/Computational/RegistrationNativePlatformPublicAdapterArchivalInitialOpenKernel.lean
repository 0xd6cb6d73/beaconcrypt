-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxChainInterpretation
import BeaconcryptCore.Computational.RegistrationBeaconRecordExecutor
/-! The exact first-record opening getters omit both chain payloads. Its actual finish publishes the same receive control and material slots under arbitrary chain interpretation, including missing plaintext and cached/future cases. No secret input, injectivity or security premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel
open RawCtxChainInterpretation RawCtxInterpretedOpening
variable {Send Receive Plaintext : Type}
abbrev Pending (Send Receive : Type) := Opening Send Receive RatchetMaterial record.OpenFrameContext

def native (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (pending : Pending Send Receive) : record.OpenAead :=
  ⟨toNative (mapOpeningChains send receive pending)⟩

def kernel (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (entry : RefinedRatchet Send Receive RatchetMaterial) : ConcreteRatchetKernel :=
  ⟨mapChains send receive entry⟩

def finish (pending : Pending Send Receive) (reply : core.option.Option Plaintext) :
    RustM (RefinedRatchet Send Receive RatchetMaterial × core.option.Option (record.OpenedRecord Plaintext)) :=
  match reply with
  | .None => RawCtxInterpretedOpening.finish pending .None
  | .Some plaintext => do
    let seq ← sequence pending
    RawCtxInterpretedOpening.finish pending (.Some ⟨plaintext, pending.context.sender_kid, seq⟩)

/-- All exact source AEAD arguments are independent of both chain interpretations, with all missing/mistagged material outcomes retained. -/
theorem request (send send' : Send → RatchetChain) (receive receive' : Receive → RatchetChain)
    (pending : Pending Send Receive) :
    (native send receive pending).request = (native send' receive' pending).request := by
  unfold record.OpenAead.request native
  rw [native_material, opening_material_chains, native_material, opening_material_chains]
  rfl

/-- The original optional record finish is the generic publication of the same control and slots, followed only by chain interpretation. -/
theorem finish_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (pending : Pending Send Receive) (reply : core.option.Option Plaintext) :
    (native send receive pending).finish reply =
      (fun result => (kernel send receive result.1, result.2)) <$> finish pending reply := by
  cases reply with
  | none =>
    simp only [native, record.OpenAead.finish, native_finish, opening_finish_chains, finish, Functor.map_map]
    rfl
  | some plaintext =>
    simp only [native, record.OpenAead.finish, ReceiveOpen.impl.context, bind_tc_ok]
    rw [native_sequence, opening_sequence_chains]
    simp only [finish, map_bind]
    congr 1
    funext seq
    rw [native_finish, opening_finish_chains, Functor.map_map]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish_source
