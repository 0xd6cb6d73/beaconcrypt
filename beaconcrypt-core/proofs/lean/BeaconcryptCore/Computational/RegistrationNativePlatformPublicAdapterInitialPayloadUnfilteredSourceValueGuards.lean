-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource
import Lean.Elab.Command

/-! Declaration-value controls for the full operational warm journal and actual unfiltered source service. These controls distinguish the newly joined native source bodies from the previous generic compiler; they do not establish an adaptive security endpoint. -/
open Lean Elab Command
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceValueGuards
private def declarationValue? :ConstantInfo→Option Expr
  | .defnInfo declaration=>some declaration.value
  | .thmInfo declaration=>some declaration.value
  | .opaqueInfo declaration=>some declaration.value
  | _=>none

private partial def valueClosure (environment :Environment) (pending :List Name)
    (visited :Std.HashSet Name) :Std.HashSet Name :=
  match pending with
  | []=>visited
  | currentName::remaining=>
    if visited.contains currentName then valueClosure environment remaining visited else
    let visited:=visited.insert currentName
    match environment.find? currentName with
    | none=>valueClosure environment remaining visited
    | some declaration=>match declarationValue? declaration with
      | none=>valueClosure environment remaining visited
      | some value=>valueClosure environment (value.getUsedConstants.toList++remaining) visited

elab "#guard_unfiltered_source_values " root:ident " includes " "[" required:ident,* "]" :command=>do
  let rootName←liftCoreM (realizeGlobalConstNoOverloadWithInfo root)
  let environment←getEnv
  let closure:=valueClosure environment [rootName] {}
  for requiredSyntax in required.getElems do
    let requiredName←liftCoreM (realizeGlobalConstNoOverloadWithInfo requiredSyntax)
    unless closure.contains requiredName do
      throwErrorAt root "unfiltered-source fact {rootName} does not reach {requiredName} through declaration values"
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceValueGuards

namespace BeaconcryptCore.Computational
#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.branch_native includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.dispatch_native includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.branch_native,
  RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch,
  RegistrationNativePlatformServerRestrictedService.branch]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual,
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.dispatch_native]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand,
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native,
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual,
  RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.query_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.backend_demand]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.literal_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_program]

#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.selected_erase includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected]

/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase does not reach BeaconcryptCore.Computational.RegistrationNativePlatformServerRestrictedService.branch through declaration values -/
#guard_msgs in
#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase includes [RegistrationNativePlatformServerRestrictedService.branch]

/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source through declaration values -/
#guard_msgs in
#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source]

end BeaconcryptCore.Computational
