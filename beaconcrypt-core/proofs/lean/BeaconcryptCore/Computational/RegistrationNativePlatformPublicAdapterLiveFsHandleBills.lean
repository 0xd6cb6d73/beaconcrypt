-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-! Public handle-client and constructed-reduction resource bills. Every INIT, both literal START and every fixed-lineage endpoint uses qWork at the source runtime of the SAME Ready and Prepared. Candidate bounds and pure/free final probing are reused; actual physical generation/startup, single preparation and outer World draws are separately billed. The CTX client bounds and candidate-slot theorem are the accepted F-WP29 endpoints below, cited without a new proof or intrinsic least bill in any exported statement. -/
set_option autoImplicit false
set_option warningAsError true

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound]
