#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check the explicit computational-completion proof and source-control roster.

The reviewed inventory binds every file's contents. This additional roster pins
the imported modules, declarations, complete dependency guards and source gates.
The Lean kernel checks the named endpoint proofs; this control only verifies their reviewed source and dependency roster.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path("beaconcrypt-core/proofs/lean/computational-completion.json")
LEAN_ROOT = Path("beaconcrypt-core/proofs/lean/BeaconcryptCore.lean")
DECLARATION = re.compile(
    r"^(?:@\[[^\n]+\][ \t]*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+[^\s(:]+",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx)\b|^\s*axiom\b|"
    r"set_option\s+(?:warningAsError\s+false|linter\.)|"
    r"#guard_msgs\s*\([^)]*drop\s+(?:error|warning)",
    re.MULTILINE,
)


SOURCE_VALUE_GUARD_PATH = (
    "beaconcrypt-core/proofs/lean/BeaconcryptCore/Computational/"
    "RegistrationNativeSourceExecutionDependencyGuards.lean"
)
NEGATIVE_SOURCE_VALUE_GUARD = (
    "/-- error: source endpoint "
    "BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.build "
    "does not reach source proof "
    "BeaconcryptCore.Refinement.AdapterSealNative.source_native "
    "through declaration values -/\n"
    "#guard_msgs in\n"
    "#guard_source_value_dependencies RegistrationNativePlatformSourceSeal.build "
    "includes [BeaconcryptCore.Refinement.AdapterSealNative.source_native]"
)


def negative_source_guard(root: str, proof: str, proof_name: str) -> str:
    """Construct the exact reviewed diagnostic and its one failing command."""
    return (
        "/-- error: source endpoint BeaconcryptCore.Computational."
        + root
        + " does not reach source proof "
        + proof
        + " through declaration values -/\n#guard_msgs in\n"
        + "#guard_source_value_dependencies "
        + root
        + " includes ["
        + proof_name
        + "]"
    )


BRANCH_GUARD_DIRECTORY = "beaconcrypt-core/proofs/lean/BeaconcryptCore/Computational/"
# Each path maps to one reviewed snippet or to a tuple of them. Every registered
# snippet must occur exactly once in its module and is the only accepted use of a
# non-dependency `#guard_msgs in` there.
REVIEWED_NEGATIVE_SOURCE_GUARDS: dict[str, str | tuple[str, ...]] = {
    SOURCE_VALUE_GUARD_PATH: NEGATIVE_SOURCE_VALUE_GUARD,
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterFinishObservedSourceGuards.lean": negative_source_guard(
        "RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program_erase",
        "BeaconcryptCore.Refinement.AdapterPublicFinishObservedBody.source",
        "BeaconcryptCore.Refinement.AdapterPublicFinishObservedBody.source",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterBundleObservedSourceGuards.lean": negative_source_guard(
        "RegistrationNativePlatformPublicAdapterBundleLoggedSource.call_erase",
        "BeaconcryptCore.Computational."
        "RegistrationNativePlatformPublicAdapterBundleObservedBody.source",
        "RegistrationNativePlatformPublicAdapterBundleObservedBody.source",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterBuildObservedSourceGuards.lean": negative_source_guard(
        "RegistrationNativePlatformPublicAdapterBuildProgramStages.sample_normalized_source",
        "BeaconcryptCore.Refinement.AdapterPublicServerBuildObservedBody.source",
        "BeaconcryptCore.Refinement.AdapterPublicServerBuildObservedBody.source",
    ),
    # Compiled declaration-value negative controls: each path lists every
    # expected-error snippet in that module, copied byte-exactly from the source.
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterArchivalIndexedValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program_source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_source includes [\n"
        "  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program_source]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource.finish_source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon_source includes [\n"
        "  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource.finish_source]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program includes [RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real]",
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps includes [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterArchivalSourceSeedValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.initialized does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.program through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterArchivalSourceSeedStartup.initialized includes [RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.program]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityValueGuards.lean": (
        "/-- error: control-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.public_J does not reach BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.create through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.public_J includes [RegistrationNativeBeaconFrontend.create]",
        "/-- error: control-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check_iff does not reach BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept.accept through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check_iff includes [RegistrationNativePlatformSourceAccept.accept]",
        "/-- error: control-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.admissible does not reach BeaconcryptCore.Computational.RegistrationServerNativeSource.agree through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.admissible includes [RegistrationServerNativeSource.agree]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_known does not reach BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation.validationReduction through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.route_known includes [AdaptiveCtxFullOutputValidation.validationReduction]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.independent_guess does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.independent_guess includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.initial_descriptor does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.initial_descriptor includes [\n"
        "  RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.challenge_equal does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.challenge_equal includes [RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal]",
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.publicQuery does not reach BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.KnownCall.key through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.publicQuery includes [AdaptiveCtxDynamicKnownKeys.KnownCall.key]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadIdealSourceValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.source_law through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal includes [RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.source_law]",
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.chargePublic does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.chargePublic includes [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadOriginValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.source_bound does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound.public_bound through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.source_bound includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound.public_bound]",
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.ordinary does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.native through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.ordinary includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.native]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionHistoryValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionExecution.initialized through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionExecution.initialized]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformOwnerInvariants.initialized does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersExecution.initialized through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformOwnerInvariants.initialized includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersExecution.initialized]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplitValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.split does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit.initialized through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.split includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit.initialized]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTargetValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget.initialized through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget.initialized]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionValueGuards.lean": (
        "/-- error: full-output endpoint BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.agreement does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_full_output_values RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.agreement includes [\n"
        "  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase does not reach BeaconcryptCore.Computational.RegistrationNativePlatformServerRestrictedService.branch through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase includes [RegistrationNativePlatformServerRestrictedService.branch]",
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary_erase does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary_erase includes [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler does not reach BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler includes [AdaptiveCtxDynamicKnownKeys.sourceImpl]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client does not reach BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client includes [AdaptiveCtxDynamicKnownKeys.sourceImpl]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler includes [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient does not reach BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient includes [AdaptiveCtxDynamicKnownKeys.sourceImpl]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient includes [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [AdaptiveCtxDynamicKnownKeys.sourceImpl]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.opening_source does not reach beaconcrypt_core.registration.BeaconRecordAead.finish through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.opening_source includes [beaconcrypt_core.registration.BeaconRecordAead.finish]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.record through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.record]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.finish through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.finish]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.accepted_mem does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.accepted_mem includes [RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal.sourceRecord through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal.sourceRecord]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.finish through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile includes [RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.finish]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.retained_recorded does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterArchivalWordReceipts.retained_recorded includes [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.agreement_safe does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.drive through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.agreement_safe includes [RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.drive]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms includes [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.literal_quiet does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.literal_quiet includes [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadWarmFullSourceValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource.client_source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource.client_source]",
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue includes [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor.application]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadWarmSdkValueGuards.lean": (
        "/-- error: unfiltered-source fact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.build_source through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_unfiltered_source_values RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.build_source]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Derivable through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh includes [RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Derivable]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Fresh does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.earlier through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Fresh includes [RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.earlier]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_supported does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_stage through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_supported includes [\n"
        "  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_stage]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_erase through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support includes [\n"
        "  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_erase]",
    ),
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityValueGuards.lean": (
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ed does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution.initialized through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ed includes [\n"
        "  RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution.initialized]",
        "/-- error: initial-payload pilot BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor does not reach BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.authenticate through declaration values -/\n"
        "#guard_msgs in\n"
        "#guard_initial_payload_values RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor includes [\n"
        "  RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.authenticate]",
    ),
}


PROOF_VALUE_GUARD_PATH = (
    BRANCH_GUARD_DIRECTORY + "RegistrationNativeProofValueGuard.lean"
)
PROOF_VALUE_CONTROL_NAMESPACE = (
    "RegistrationNativeSourceExecutionDependencyGuards.Controls."
)
PROOF_VALUE_CONTROL_NAMES = (
    "ignoredApplication",
    "binderTypeOnly",
    "unusedLet",
    "betaOnly",
    "typeArgumentOnly",
    "nestedTypeArgumentOnly",
    "letTypeOnly",
    "wrappedIgnored",
)
FULL_OUTPUT_VALUE_GUARD_PATH = (
    BRANCH_GUARD_DIRECTORY + "FullOutputValidationValueGuards.lean"
)
REVIEWED_NEGATIVE_SOURCE_GUARD_GROUPS = {
    SOURCE_VALUE_GUARD_PATH: (
        NEGATIVE_SOURCE_VALUE_GUARD,
        negative_source_guard(
            "RegistrationNativeAdHashCache.effects_hash_cached",
            "BeaconcryptCore.Computational.RegistrationServerAdHash.state_hash_receipt",
            "RegistrationServerAdHash.state_hash_receipt",
        ),
        negative_source_guard(
            "RegistrationNativePlatformCtxSdk.pin_source",
            "BeaconcryptCore.Computational.RegistrationNativePlatformCtxSdk.adHash_source",
            "RegistrationNativePlatformCtxSdk.adHash_source",
        ),
    ),
    PROOF_VALUE_GUARD_PATH: tuple(
        negative_source_guard(
            PROOF_VALUE_CONTROL_NAMESPACE + name,
            "BeaconcryptCore.Computational." + PROOF_VALUE_CONTROL_NAMESPACE + "anchor",
            "anchor",
        ).replace(
            "#guard_source_value_dependencies " + PROOF_VALUE_CONTROL_NAMESPACE + name,
            "#guard_source_value_dependencies " + name,
        )
        for name in PROOF_VALUE_CONTROL_NAMES
    ),
    FULL_OUTPUT_VALUE_GUARD_PATH: tuple(
        "/-- error: full-output endpoint BeaconcryptCore.Computational."
        "FullOutputValidationValueGuards.Controls."
        + name
        + " does not reach BeaconcryptCore.Computational."
        "FullOutputValidationValueGuards.Controls.anchor through declaration values -/\n"
        "#guard_msgs in\n#guard_full_output_values "
        + name
        + " includes [anchor]"
        for name in PROOF_VALUE_CONTROL_NAMES
    ),
}


# Preserve upstream AD and value-control groups in the same exact registry.
REVIEWED_NEGATIVE_SOURCE_GUARDS.update(REVIEWED_NEGATIVE_SOURCE_GUARD_GROUPS)

# Retain every original initial-payload negative while registering the same
# reviewed type/liveness controls as the native and full-output walkers.
INITIAL_PAYLOAD_VALUE_GUARD_PATH = (
    BRANCH_GUARD_DIRECTORY
    + "RegistrationNativePlatformPublicAdapterInitialPayloadValueGuards.lean"
)
REVIEWED_NEGATIVE_SOURCE_GUARDS[INITIAL_PAYLOAD_VALUE_GUARD_PATH] += tuple(
    "/-- error: initial-payload pilot BeaconcryptCore.Computational."
    "RegistrationNativePlatformPublicAdapterInitialPayloadValueGuards.Controls."
    + name
    + " does not reach BeaconcryptCore.Computational."
    "RegistrationNativePlatformPublicAdapterInitialPayloadValueGuards.Controls.anchor "
    "through declaration values -/\n"
    "#guard_msgs in\n#guard_initial_payload_values "
    + name
    + " includes [anchor]"
    for name in PROOF_VALUE_CONTROL_NAMES
)


def fail(message: str) -> None:
    raise ValueError(message)


NEGATIVE_GUARD = "\n#guard_msgs in\n"


def reviewed_negative_guards(name: str) -> tuple[str, ...]:
    """Return the exact reviewed negative snippets registered for one module."""
    reviewed = REVIEWED_NEGATIVE_SOURCE_GUARDS.get(name, ())
    snippets = (reviewed,) if isinstance(reviewed, str) else reviewed
    if not isinstance(snippets, tuple) or len(set(snippets)) != len(snippets):
        fail(f"duplicate or malformed reviewed negative registry: {name}")
    for snippet in snippets:
        if (
            not isinstance(snippet, str)
            or not snippet.startswith("/-- error: ")
            or snippet.count("#guard_msgs") != 1
            or snippet.count(" -/" + NEGATIVE_GUARD) != 1
            or snippet.count("/--") != 1
        ):
            fail(f"malformed reviewed negative control: {name}")
    return snippets


def read_manifest(root: Path = ROOT) -> dict:
    value = json.loads((root / MANIFEST).read_text())
    if set(value) != {"version", "artifacts", "sourceChecks", "tests"}:
        fail("unexpected computational-completion manifest fields")
    if value["version"] != 1:
        fail("unsupported computational-completion manifest version")
    return value


def checked_path(root: Path, name: str) -> Path:
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts:
        fail(f"nonlocal roster path: {name}")
    path = root / relative
    if path.is_symlink() or not path.is_file():
        fail(f"missing or symbolic-link roster artifact: {name}")
    return path


def guard_blocks(text: str) -> list[str]:
    # Start at the final documentation comment immediately before each guard.
    # Restricting the match to a single comment prevents one guard from hiding
    # unguarded print commands or another theorem's expected dependency output.
    # Lean permits the expected info and closing delimiter on separate lines;
    # retain the exact comment while requiring adjacent, complete command lines.
    return re.findall(
        r"/--[ \t\r\n]+info: (?:(?!-/).)*[ \t\r\n]+-/"
        r"[ \t\r\n]*^#guard_msgs in$[ \t\r\n]+^#print axioms [^\r\n]+",
        text,
        re.DOTALL | re.MULTILINE,
    )


def check_roster(root: Path = ROOT, manifest: dict | None = None) -> None:
    manifest = read_manifest(root) if manifest is None else manifest
    for reviewed in REVIEWED_NEGATIVE_SOURCE_GUARDS:
        reviewed_negative_guards(reviewed)
    entries = manifest["artifacts"]
    paths = [entry["path"] for entry in entries]
    if paths != sorted(set(paths)):
        fail("artifact roster must be sorted and unique")
    imports = (root / LEAN_ROOT).read_text().splitlines()
    for entry in entries:
        if set(entry) != {"path", "category", "declarations", "guards"}:
            fail(f"unexpected artifact fields: {entry.get('path')}")
        name = entry["path"]
        text = checked_path(root, name).read_text()
        if entry["category"] not in {
            "generated-lean",
            "handwritten-lean",
            "lean-control",
            "validation",
        }:
            fail(f"invalid artifact category: {name}")
        if not name.endswith(".lean"):
            if entry["declarations"] or entry["guards"]:
                fail(f"non-Lean artifact contains a theorem roster: {name}")
            continue
        module = name.removeprefix("beaconcrypt-core/proofs/lean/")
        module = module.removesuffix(".lean").replace("/", ".")
        if imports.count(f"import {module}") != 1:
            fail(f"missing or duplicate verification-root import: {module}")
        if text.splitlines().count("set_option warningAsError true") != 1:
            fail(f"strict warnings missing or duplicated: {name}")
        if FORBIDDEN.search(text):
            fail(f"placeholder or warning/error suppression: {name}")
        if DECLARATION.findall(text) != entry["declarations"]:
            fail(f"theorem declaration roster changed: {name}")
        blocks = guard_blocks(text)
        if blocks != entry["guards"]:
            fail(f"exact guarded dependency roster changed: {name}")
        if len(blocks) != len(re.findall(r"^#print axioms ", text, re.MULTILINE)):
            fail(f"unguarded dependency output: {name}")
        negative_guards = set()
        for snippet in reviewed_negative_guards(name):
            occurrences = text.count(snippet)
            if occurrences > 1:
                fail(f"duplicate source dependency negative control: {name}")
            if occurrences == 0:
                fail(f"reviewed negative control missing: {name}")
            negative_guards.add(text.index(snippet) + snippet.index(NEGATIVE_GUARD))
        if len(blocks) + len(negative_guards) != len(
            re.findall(r"^#guard_msgs in$", text, re.MULTILINE)
        ):
            fail(f"unreviewed message guard: {name}")
        public_declarations = [
            declaration
            for declaration in entry["declarations"]
            if not re.search(r"\bprivate\b", declaration)
        ]
        if entry["category"] == "handwritten-lean" and len(public_declarations) > len(
            blocks
        ):
            fail(f"public theorem lacks a reviewed dependency guard: {name}")
        for block in blocks:
            if "depends on axioms:" in block:
                names = re.search(r"depends on axioms: \[([^]]*)\]", block)
                if names is None or not set(names[1].replace("\n", "").split(",")):
                    fail(f"invalid dependency output: {name}")
                if any(
                    word.strip() not in {"propext", "Classical.choice", "Quot.sound"}
                    for word in names[1].split(",")
                ):
                    fail(f"nonstandard proof dependency: {name}")
            elif "does not depend on any axioms" not in block:
                fail(f"unexpected dependency output: {name}")
    scripts = [entry["path"] for entry in entries if entry["category"] == "validation"]
    for commands in (manifest["sourceChecks"], manifest["tests"]):
        if len(commands) != len({tuple(command) for command in commands}):
            fail("duplicate source gate")
        for command in commands:
            if not command or command[0] not in scripts:
                fail(f"unreviewed source gate: {command}")
            checked_path(root, command[0])
    for command in manifest["sourceChecks"]:
        name = Path(command[0]).name
        if name.startswith("extract_"):
            expected = ["--check-source"]
        elif name.startswith("lift_"):
            expected = ["--check"]
        elif name == "certify_registration_shallow_dispatch.py":
            expected = []
        else:
            fail(f"unrecognized source checker: {command}")
        if command[1:] != expected:
            fail(f"source checker must run its read-only mode: {command}")
    for command in manifest["tests"]:
        if len(command) != 1 or not Path(command[0]).name.startswith("test_"):
            fail(f"invalid negative-control command: {command}")
    missing = {
        name
        for name in scripts
        if Path(name).name.startswith("test_") and [name] not in manifest["tests"]
    }
    if missing:
        fail(f"source controls omitted: {sorted(missing)}")


def run_commands(commands: list[list[str]], root: Path = ROOT) -> None:
    for command in commands:
        subprocess.run([sys.executable, *command], cwd=root, check=True)


def fresh_extraction_commands(
    manifest: dict, workspace: Path, root: Path = ROOT
) -> list[list[str]]:
    work, root = workspace.resolve(), root.resolve()
    if work == root or root in work.parents or work in root.parents:
        fail("fresh extraction workspace must be outside the checkout")
    selected = []
    for command in manifest["sourceChecks"]:
        if Path(command[0]).name.startswith("extract_"):
            if command[1:] != ["--check-source"]:
                fail(f"invalid fresh extraction control: {command}")
            selected.append(command[0])
    work.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix="computational-completion-", dir=work))
    return [
        [script, "--check", "--work-dir", str(fresh / Path(script).stem)]
        for script in selected
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-roster", action="store_true")
    mode.add_argument("--check-sources", action="store_true")
    mode.add_argument(
        "--paths",
        choices=["generated-lean", "handwritten-lean", "lean-control", "validation"],
    )
    mode.add_argument("--check-extractions", type=Path, metavar="WORK_DIR")
    args = parser.parse_args()
    manifest = read_manifest()
    check_roster(manifest=manifest)
    if args.paths:
        for entry in manifest["artifacts"]:
            if entry["category"] == args.paths:
                print(
                    Path(entry["path"]).relative_to("beaconcrypt-core")
                    if entry["path"].startswith("beaconcrypt-core/")
                    else "../" + entry["path"]
                )
    elif args.check_sources:
        run_commands(manifest["tests"])
        run_commands(manifest["sourceChecks"])
    elif args.check_extractions:
        run_commands(fresh_extraction_commands(manifest, args.check_extractions))
    else:
        print(
            f"Computational completion roster matches: {len(manifest['artifacts'])} artifacts."
        )


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, json.JSONDecodeError) as error:
        raise SystemExit(f"computational completion gate: {error}") from error
