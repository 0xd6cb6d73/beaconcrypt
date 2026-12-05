-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteRecordRoute

/-! Final CTX target-cell route exports. Generic clients keep arbitrary upper spec/result/private state over the actual native observation ABI. The record instances retain the original UNSTOPPED atDepth event, both directions/all depths including zero, exact target-key gate and original checked CTX maps. This aggregate adds no protocol or theorem declaration. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

#guard_full_output_values ctxRun includes [ctxRunOf, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler, Sampling.sample]
#guard_full_output_values ctxRun excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component, RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint]
#guard_full_output_values ctx_route_unfiltered_of includes [withhold_world_of, slot_joint_world, eventK_truncate]
#guard_full_output_values ctx_route_unfiltered includes [ctx_route_unfiltered_of, RecordEvent.client, record_span_fits]
#guard_full_output_values key_route includes [key_route_of, slot_joint_world]
#guard_full_output_values ctxClient includes [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient, ctxRun, ctxDecision, ctxCands]
#guard_full_output_values ctxJoint includes [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint, AdaptiveCtxDynamicKnownKeys.sourceImpl]
#guard_full_output_values stoppedAtDepth includes [ctxJoint, ctxDecision, ctxCands]
#guard_full_output_values ctx_route_key includes [ctx_route_key_of]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning
