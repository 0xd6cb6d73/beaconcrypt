#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check local replicated Beacon correspondences and concrete active-tail controls.

The private-token prior-attempt diagnostic remains unknown. Finite tail traces
are separate from the unbounded correspondences and are not authentication.
"""

import argparse
import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "registration_set_checker", HERE / "check-registration-set.py"
)
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
PRIMARY = [
    "event(RegistrationBeaconReturned(owner_2,attempt_2,payload)) ==> event(RegistrationBeaconAttempt(owner_2,attempt_2,raw_1))",
    "event(RegistrationBeaconCommitted(owner_2,attempt_2,raw_1,assigned_1,ad,payload,send_1,receive_1,cache)) ==> event(RegistrationBeaconOpened(owner_2,attempt_2,first_sequence,registration_payload(beaconcrypt_core__pqxdh__RegistrationKeyIdBinding(sender_id_le64(assigned_1)),registration_response_nonempty(payload)),frame_1))",
    "event(RegistrationBeaconCommitted(owner_2,attempt_2,raw_1,assigned_1,ad,payload,send_1,receive_1,cache)) ==> event(RegistrationBeaconPrepared(owner_2,attempt_2,root_1,send_1,initial)) && event(RegistrationBeaconRawPlan(owner_2,attempt_2,first_sequence,material_52,receive_1,cache)) && cache = receive_cache_empty",
    "event(RegistrationBeaconFailed(owner_2,attempt_2)) ==> event(RegistrationBeaconAttempt(owner_2,attempt_2,raw_1))",
    "event(RegistrationBeaconDhComplete(owner_2,attempt_2,server)) ==> event(RegistrationBeaconDecapsulated(owner_2,attempt_2,ciphertext_1))",
    "event(RegistrationBeaconOpened(owner_2,attempt_2,target_2,opened_52,frame_1)) ==> event(RegistrationBeaconRawPlan(owner_2,attempt_2,target_2,material_52,next_52,skipped_1327))",
    "event(RegistrationBeaconClosedRejected(owner_2,attempt_2)) ==> event(RegistrationBeaconAttempt(owner_2,prior,raw_1))",
    "event(RegistrationBeaconPinRejected(owner_2,attempt_2,server)) ==> event(RegistrationBeaconDhComplete(owner_2,attempt_2,server)) && event(RegistrationBeaconSharedCleared(owner_2,attempt_2))",
    "event(RegistrationBeaconCommitted(owner_2,attempt_2,raw_1,assigned_1,ad,payload,send_1,receive_1,cache)) ==> event(RegistrationBeaconPrepared(owner_2,attempt_2,root_1,send_1,hkdf_first_32(hkdf_sha512_no_salt(root_1,initial_ratchet_domain)))) && send_1 = hkdf_second_32(hkdf_sha512_no_salt(root_1,initial_ratchet_domain)) && receive_1 = hkdf_second_32(hkdf_sha512_no_salt(hkdf_first_32(hkdf_sha512_no_salt(root_1,initial_ratchet_domain)),symmetric_ratchet_domain)) && cache = receive_cache_empty",
    "event(RegistrationBeaconRejected(owner_2,attempt_2)) ==> event(RegistrationBeaconAttempt(owner_2,attempt_2,raw_1))",
]
VERDICTS = ["true"] * 6 + ["unknown", "true", "true", "true"]
TAIL = [
    "not event(RegistrationBeaconControlFirstSuccess)",
    "not event(RegistrationBeaconControlFirstFailure)",
    "not event(RegistrationBeaconControlRetrySuccess)",
    "not event(RegistrationBeaconControlRetryFailure)",
    "not event(RegistrationBeaconOpened(owner,attempt,target,opened,frame))",
    "not event(RegistrationBeaconPinRejected(owner,attempt,server))",
    "not event(RegistrationBeaconDhComplete(owner,attempt,server))",
    "not event(RegistrationBeaconSharedCleared(owner,attempt))",
]
VARIABLE = re.compile(
    r"\b(?:owner|attempt|payload|raw|assigned|ad|send|receive|cache|frame|root|initial|material|server|ciphertext|target|opened|next|skipped|prior)(?:_[0-9]+)?\b(?!\s*\()"
)


def canonical_query(query):
    """Ignore only bound-variable alpha names, preserving equality/distinctness."""
    names = {}

    def replace(match):
        token = match.group()
        if token not in names:
            names[token] = "V" + str(len(names))
        return names[token]

    return VARIABLE.sub(replace, query)


def check_output(output, queries, verdicts, traces):
    # Reconstructed traces belong before the summary, never after it.
    if output.count("A trace has been found.") != traces:
        raise ValueError("unexpected reconstructed trace outside the result phase")
    # Normalize only query lines, never constants, verdicts or trace receipts.
    normalized = re.sub(
        r"^(RESULT |Query )(.+)$",
        lambda m: m[1] + canonical_query(m[2]),
        output,
        flags=re.M,
    )
    BASE.check_output(
        normalized, [canonical_query(q) for q in queries], verdicts, traces
    )


def ordered(text, tokens, label):
    positions = [text.index(token) for token in tokens]
    if positions != sorted(positions) or len(set(positions)) != len(positions):
        raise ValueError("reviewed " + label + " order changed")


def check_source_order():
    """Reviewed drift check, not a Rust/applied-pi compiler."""
    BASE.check_source_order()
    root = HERE.parents[2]
    body = BASE.source_order(
        root,
        "beaconcrypt/src/beacon.rs",
        "fn finish_registration(&mut self, bytes:",
        [
            "BeaconState::InitSent { pending, .. } => pending.aborted_state()",
            "core::mem::replace(&mut self.state, BeaconState::Aborted { control: aborted })",
            "BeaconState::InitSent { pending, prekey, onetime_key, pq_key, } = previous",
            "decode_response(bytes).and_then(|response| { ResponsePacket::from_slices(response.identity_key, response.ephemeral_key, response.kem_cipher_text, response.key_id, response.app_cipher_text, response.signature,)",
            "auth::authenticate_response(pending, packet)",
            "Err(auth::ResponseFailure::Rejected(rejected)) => { self.state = BeaconState::InitSent { pending: rejected.into_pending(), prekey, onetime_key, pq_key, }; return None; }",
            "Err(auth::ResponseFailure::Aborted(control)) => { self.state = BeaconState::Aborted { control }; return None; }",
            "crate::pqxdh::execute_beacon_agreement(agreement::begin_beacon_agreement(authenticated), crate::pqxdh::RegistrationKeys { identity_secret: self.identity_sk(), beacon_prekey: Some(&prekey.secret_key), beacon_one_time: Some(&onetime_key.secret_key), beacon_kem: Some(&pq_key.secret_key), },)",
            "AgreementEffect::BeaconComplete(agreement) => agreement,",
            "AgreementEffect::Rejected(Some(control)) => { self.state = BeaconState::Aborted { control }; return None; }",
            "registration::begin_beacon_completion(agreement)",
            "crate::ratchet::initial_ratchet_hkdf(pending.request())",
            "let mut effect = match pending.resume(Some(response))",
            "registration::BeaconInitialOpen::KdfRequested(pending) => { let response = crate::ratchet::ratchet_hkdf(pending.request()); pending.resume(Some(response)) }",
            "registration::BeaconInitialOpen::CommitmentRequested(mut pending)",
            "crate::ratchet::execute_commitment_hash(pending.transcript_mut())",
            "beaconcrypt_crypto::utils::memcmp(&commitment, pending.supplied_commitment(),)",
            "None => false",
            "pending.resume(matches)",
            "registration::BeaconInitialOpen::AeadRequested(pending)",
            "let plaintext = crate::ratchet::execute_open_request(pending.request());",
            "let completed = match pending.finish(plaintext.as_deref())",
            "completed.into_parts()",
            "self.identity_key_kid = binding.assigned_key_id();",
            "self.state = BeaconState::Established",
            "return Some(plaintext);",
        ],
        "impl ProviderBeacon for Beacon {",
    )
    # Three post-agreement continuations install Aborted through Err(control), the post-verification authentication failure through its own Aborted arm, and only the pre-verification rejection restores InitSent.
    if (
        body.count(
            "Err(control)=>{self.state=BeaconState::Aborted{control};returnNone;}"
        )
        != 3
        or body.count("self.state=BeaconState::InitSent{") != 1
    ):
        raise ValueError("active core terminal failure installation changed")
    # Every failure before the pinned Server ML-DSA-65 signature verifies is Rejected with the intact pending registration; the AD hash after verification is the only Aborted failure of response authentication.
    auth = BASE.source_order(
        root,
        "beaconcrypt/src/auth.rs",
        "pub(crate) fn authenticate_response",
        [
            "match beaconcrypt_core::registration::begin_response_authentication(pending, packet) { Ok(pending) => pending, Err(rejected) => return Err(ResponseFailure::Rejected(rejected)), };",
            "let digest = execute_hash(&pending.request()); let pending = match pending.resume(digest) { Ok(pending) => pending, Err(rejected) => return Err(ResponseFailure::Rejected(rejected)), };",
            "let verified = verify_requested(&pending.request()); let pending = match pending.resume(verified) { Ok(pending) => pending, Err(rejected) => return Err(ResponseFailure::Rejected(rejected)), };",
            "let digest = execute_hash(&pending.request()); match pending.resume(digest) { Ok(authenticated) => Ok(authenticated), Err(aborted) => Err(ResponseFailure::Aborted(aborted)), }",
        ],
    )
    if (
        auth.count("ResponseFailure::Rejected(") != 3
        or auth.count("ResponseFailure::Aborted(") != 1
    ):
        raise ValueError("response authentication failure classification changed")
    for anchor, tokens in [
        (
            "pub fn begin_response_authentication<'a>(",
            [
                "None => return Err(reject_response(pending)),",
                "Err(_) => return Err(reject_response(pending)),",
            ],
        ),
        (
            "impl<'a> ResponseHash<'a>",
            ["None => return Err(reject_response(self.pending)),"],
        ),
        (
            "impl<'a> ResponseMldsaVerification<'a>",
            ["if !verified { return Err(reject_response(self.pending)); }"],
        ),
    ]:
        BASE.source_order(root, "beaconcrypt-core/src/registration.rs", anchor, tokens)
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub struct RejectedResponse",
        ["pending: BeaconPending,"],
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "const fn reject_response(",
        ["RejectedResponse { pending }"],
    )
    begin = BASE.rust_body(
        root, "beaconcrypt-core/src/agreement.rs", "pub fn begin_beacon_agreement"
    )
    if "response.identity_key!=pinned.identity_public_key" in begin:
        raise ValueError(
            "outer Ed identity rejection moved ahead of the reviewed DH trace"
        )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/agreement.rs",
        "pub fn begin_beacon_agreement",
        [
            "authenticated.into_parts()",
            "control.expected_server_binding()",
            "binding.server_pin().binding()",
            "AgreementEffect::ConvertPublic",
        ],
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/agreement.rs",
        "fn finish_dh(",
        [
            "dh1: *state.dh1.as_bytes()",
            "dh2: *state.dh2.as_bytes()",
            "dh3: *state.dh3.as_bytes()",
            "dh4: *state.dh4.as_bytes()",
            "kem_shared_secret: *state.kem.as_bytes()",
            "AgreementInput::Beacon",
            "response_server_identity: response.identity_key",
            "assigned_key_id: response.key_id",
            "pqxdh::beacon_prepare_finish(control, &inputs)",
            "AgreementCandidate::Beacon",
            "AgreementEffect::RootKdf",
        ],
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub fn begin_beacon_completion",
        [
            "crate::pqxdh::start_beacon_candidate_ratchet_kdf(&agreement.candidate, agreement.root.as_bytes(),)",
            "BeaconInitialKdf { agreement, pending }",
        ],
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub fn resume(",
        [
            "None => { return Err(crate::pqxdh::beacon_abort_candidate(self.agreement.candidate,)); }",
            "let kernel = crate::pqxdh::resume_initial_ratchet_kdf(self.pending, response);",
            "records::begin_record_receive(kernel, 1, self.agreement.application_ciphertext, self.agreement.binding.associated_data(), self.agreement.candidate.server_key_id(),)",
            "normalize_beacon_open(self.agreement, effect)",
        ],
        "impl<'a> BeaconInitialKdf<'a>",
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "fn normalize_beacon_open<'a>(",
        [
            "records::RecordReceiveEffect::Rejected(_)",
            "Err(crate::pqxdh::beacon_abort_candidate(agreement.candidate))",
            "records::RecordReceiveEffect::KdfRequested(pending)",
            "BeaconInitialOpen::KdfRequested(BeaconRecordKdf { agreement, pending, })",
            "records::RecordReceiveEffect::CommitmentRequested(pending)",
            "BeaconInitialOpen::CommitmentRequested(BeaconRecordCommitment { agreement, pending })",
            "records::RecordReceiveEffect::AeadRequested(pending)",
            "BeaconInitialOpen::AeadRequested(BeaconRecordAead { agreement, pending, })",
        ],
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub fn resume(",
        [
            "None => { return Err(crate::pqxdh::beacon_abort_candidate(self.agreement.candidate,)); }",
            "normalize_beacon_open(self.agreement, self.pending.resume(response))",
        ],
        "impl<'a> BeaconRecordKdf<'a>",
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub fn resume(",
        [
            "normalize_beacon_open(self.agreement, self.pending.resume(commitment_matches))"
        ],
        "impl<'a> BeaconRecordCommitment<'a>",
    )
    BASE.source_order(
        root,
        "beaconcrypt-core/src/registration.rs",
        "pub fn finish<'plaintext>(",
        [
            "let rejected = crate::pqxdh::BeaconAborted::new(self.agreement.candidate.server_key_id());",
            "let (kernel, opened) = self.pending.finish(plaintext);",
            "Some(opened) => opened, None => return Err(rejected)",
            "opened.plaintext.len() <= crate::pqxdh::REGISTRATION_KEY_ID_BINDING_SIZE",
            "split_at(crate::pqxdh::REGISTRATION_KEY_ID_BINDING_SIZE)",
            "crate::pqxdh::authenticate_registration_key_id_binding(self.agreement.candidate, opened.key_id, prefix,)",
            "self.agreement.binding.finish(authenticated.assigned_key_id())",
            "crate::pqxdh::beacon_commit(authenticated)",
            "kernel, application,",
        ],
        "impl BeaconRecordAead<'_>",
    )
    model = (HERE / "registration-beacon-admission.pvl").read_text()
    owner = model[model.index("let RegistrationBeaconOwner(") :]
    ordered(
        owner,
        [
            "new identity_secret",
            "new prekey_secret",
            "new pq_secret",
            "new one_time_secret",
            "sign(tag_x25519_prekey",
            "sign(tag_x25519_one_time",
            "sign(tag_mlkem768",
            "in(owner,",
            "in(token,",
            "event RegistrationBeaconAttempt",
            "RegistrationBeaconPrepare",
        ],
        "Beacon owner",
    )
    prepare = model[
        model.index("let RegistrationBeaconPrepare(") : model.index(
            "let RegistrationBeaconOwner("
        )
    ]
    ordered(
        prepare,
        [
            "x25519_public_from_ed",
            "mlkem_decapsulate",
            "let dh1",
            "let dh2",
            "let dh3",
            "let dh4",
            "RegistrationBeaconDhComplete",
            "RegistrationBeaconSharedCleared",
            "if server_identity = pinned_identity",
            "build_root_key_input",
            "let root = pqxdh_root",
            "RegistrationBeaconAfterRoot",
        ],
        "Beacon preparation",
    )
    opening = model[
        model.index("let RegistrationBeaconOpen(") : model.index(
            "let RegistrationBeaconAfterRoot("
        )
    ]
    ordered(
        opening,
        [
            "RegistrationBeaconRawPlan",
            "open_frame(",
            "RegistrationBeaconOpened",
            "if admitted then",
            "let registration_payload(=binding",
            "registration_beacon_established",
            "RegistrationBeaconCommitted",
            "RegistrationBeaconReturned",
        ],
        "raw opening/commit",
    )
    for stage in range(1, 16):
        if model.count(f"if failure_stage <> {stage} then") != 1:
            raise ValueError("optional failure routing changed")
    for token in [
        "general_prefix_1(receive)",
        "general_initial_plan(target, receive)",
        "material, next, skipped, true, failure_stage)",
        "material, next, skipped, false, failure_stage)",
        "out(token, registration_beacon_aborted())",
        "(out(token, registration_beacon_init_sent()) | out(reply, registration_beacon_failure()))",
    ]:
        if model.count(token) != 1:
            raise ValueError("source plan/abort anchor changed: " + token)
    # The decode failure and stages 1..3 precede the signature check and keep the registration pending; stage 4 and every later failure abort. The four outermost failure continuations of the preparation are those cases.
    routes = [
        line.strip()
        for line in prepare.split("\n")
        if line.strip().startswith(") else RegistrationBeacon")
    ]
    if (
        model.count("RegistrationBeaconRejection(") != 5
        or len(routes) != 19
        or any("Rejection(" in line for line in routes[:-4])
        or routes[-4:]
        != [") else RegistrationBeaconRejection(owner, token, reply, attempt)"] * 3
        + [") else RegistrationBeaconRejection(owner, token, reply, attempt)."]
    ):
        raise ValueError("pre-verification rejection routing changed")
    if "get registration_set_origin" in model or "new assigned" in model:
        raise ValueError("origin or fresh-ID admission added")
    subprocess.run(
        ["python3", str(HERE / "generate-general-registration.py"), "--check"],
        check=True,
        capture_output=True,
        text=True,
    )


def run(proverif, model, queries, process, log, timeout):
    command = [proverif]
    for name in [
        "production-transcript-interface.pvl",
        "crypto.pvl",
        "extraction/lib.pvl",
        "environment.pvl",
        "general-registration-cache.pvl",
        "general-registration-continuation.pvl",
        "general-registration-admission.pvl",
        "registration-set-admission.pvl",
        "registration-set-response.pvl",
    ]:
        command += ["-lib", str(HERE / name)]
    command += ["-lib", str(model), "-lib", str(queries), str(process)]
    completed = subprocess.run(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=timeout,
    )
    log.write_text(completed.stdout)
    if completed.returncode:
        raise ValueError(f"ProVerif exited {completed.returncode}: {log}")
    return completed.stdout


def sequence(n):
    if n == 0:
        return "general_zero_sequence()"
    return "next_sequence(" * (n - 1) + "first_sequence()" + ")" * (n - 1)


def control_cases():
    success = ["false", "true", "true", "false", "false", "true", "false", "false"]
    rejected = ["true", "false", "true", "false", "true", "true", "false", "false"]
    cases = [("success", [], success)]
    for target in [0, 2, 51, 52]:
        edits = [("let target = first_sequence()", "let target = " + sequence(target))]
        if target in [2, 51]:
            edits += [("general_prefix_1(chain)", f"general_prefix_{target}(chain)")]
        verdicts = rejected.copy()
        if target in [2, 51]:
            verdicts[4] = "false"
        cases.append((f"sequence-{target}", edits, verdicts))
    for name, replacement in [
        (
            "wrong-prefix",
            "registration_payload(beaconcrypt_core__pqxdh__RegistrationKeyIdBinding(key_id_encoding(registration_response_identifier(2))), registration_response_nonempty(BEACON_CONTROL_PAYLOAD))",
        ),
        (
            "empty-suffix",
            "registration_payload(binding, registration_response_empty())",
        ),
        ("unframed-plaintext", "BEACON_CONTROL_PAYLOAD"),
    ]:
        verdicts = rejected.copy()
        verdicts[4] = "false"
        cases.append(
            (
                name,
                [
                    (
                        "let plaintext = correct_plaintext",
                        "let plaintext = " + replacement,
                    )
                ],
                verdicts,
            )
        )
    cases.append(
        (
            "unframed-record",
            [
                (
                    "let first_frame = seal_frame(material, associated_data, target, server_id, plaintext)",
                    "let first_frame = BEACON_CONTROL_PAYLOAD",
                )
            ],
            rejected.copy(),
        )
    )
    no_prefix = ["true", "false", "true", "false", "true", "true", "true", "true"]
    # A pre-verification rejection restores InitSent: the genuine retry completes and no retry closes.
    restored = ["true", "false", "false", "true", "false", "true", "false", "false"]
    cases.append(
        (
            "malformed-response",
            [
                (
                    "let first_raw = kex_response(server, x25519_public(ephemeral_secret), ciphertext, first_frame, assigned)",
                    "let first_raw = BEACON_CONTROL_PAYLOAD",
                )
            ],
            restored,
        )
    )
    verdicts = rejected.copy()
    verdicts[5] = "false"
    cases.append(
        (
            "wrong-pin",
            [("let pinned = server", "let pinned = ed_public(BEACON_CONTROL_OTHER)")],
            verdicts,
        )
    )
    for stage in range(1, 16):
        if stage <= 3:
            verdicts = restored.copy()
        elif stage <= 10:
            verdicts = no_prefix.copy()
        else:
            verdicts = rejected.copy()
        cases.append(
            (
                f"failure-{stage}",
                [
                    (
                        "one_time_secret, pq_secret, 0)\n  | in(first_reply",
                        f"one_time_secret, pq_secret, {stage})\n  | in(first_reply",
                    )
                ],
                verdicts,
            )
        )
    return cases


def single_preparation(text):
    """Restrict only the concrete edge fixture to one real source preparation."""
    call = (
        "RegistrationBeaconControlRetry(owner, token, retry_reply, retry_raw, pinned,\n"
        "        server_id, identity_secret, prekey_secret, pq_secret, one_time_secret)"
    )
    if text.count(call) != 2:
        raise ValueError("finite control retry anchors changed")
    return text.replace(call, "0")


def check(proverif, logdir, timeout):
    check_source_order()
    model = HERE / "registration-beacon-admission.pvl"
    output = run(
        proverif,
        model,
        HERE / "registration-beacon-admission-queries.pvl",
        HERE / "registration-beacon-admission.pv",
        logdir / "correspondences.log",
        timeout,
    )
    check_output(output, PRIMARY, VERDICTS, 0)
    print(
        "replicated correspondence results: nine true, one explicit unknown",
        flush=True,
    )
    check_controls(proverif, logdir, timeout)


def check_controls(proverif, logdir, timeout):
    """Recheck the concrete controls separately after a fixture-only edit."""
    model = HERE / "registration-beacon-admission.pvl"
    tail = (HERE / "registration-beacon-control.pv").read_text()
    with tempfile.TemporaryDirectory(
        prefix="beaconcrypt-beacon-controls-"
    ) as directory:
        scratch = Path(directory)
        for name, edits, verdicts in control_cases():
            fixture = scratch / (name + ".pv")
            text = tail
            for old, new in edits:
                text = BASE.exact_replace(text, old, new)
            queries = HERE / "registration-beacon-control-queries.pvl"
            expected = TAIL
            if name == "sequence-51":
                # Keep the real preparation but omit the second finite call at
                # this long-chain edge. Other controls check actual retries.
                text = single_preparation(text)
                queries = scratch / "boundary-queries.pvl"
                query_text = (
                    HERE / "registration-beacon-control-queries.pvl"
                ).read_text()
                for event in [
                    "RegistrationBeaconControlRetrySuccess",
                    "RegistrationBeaconControlRetryFailure",
                ]:
                    query_text = BASE.exact_replace(
                        query_text, f"query event({event}()).\n", ""
                    )
                queries.write_text(query_text)
                positions = [0, 1, 4, 5, 6, 7]
                expected = [TAIL[i] for i in positions]
                verdicts = [verdicts[i] for i in positions]
            fixture.write_text(text)
            output = run(
                proverif, model, queries, fixture, logdir / (name + ".log"), timeout
            )
            check_output(output, expected, verdicts, verdicts.count("false"))
            print("active-tail control " + name + " passed", flush=True)
        sensitivity = [
            (
                "omit-sequence",
                "if admitted then (",
                "if true then (",
                "sequence-2",
                ["false", "true", "true", "false", "false", "true", "false", "false"],
            ),
            (
                "omit-binding",
                "let registration_payload(=binding,",
                "let registration_payload(unchecked_binding,",
                "wrong-prefix",
                ["false", "true", "true", "false", "false", "true", "false", "false"],
            ),
            (
                "retain-init",
                "out(token, registration_beacon_aborted())",
                "out(token, registration_beacon_init_sent())",
                "failure-4",
                ["true", "false", "false", "true", "false", "true", "false", "false"],
            ),
            (
                "abort-rejection",
                "(out(token, registration_beacon_init_sent()) | out(reply, registration_beacon_failure()))",
                "(out(token, registration_beacon_aborted()) | out(reply, registration_beacon_failure()))",
                "failure-1",
                ["true", "false", "true", "false", "true", "true", "true", "true"],
            ),
        ]
        for name, old, new, case, verdicts in sensitivity:
            changed = scratch / (name + ".pvl")
            changed.write_text(BASE.exact_replace(model.read_text(), old, new))
            output = run(
                proverif,
                changed,
                HERE / "registration-beacon-control-queries.pvl",
                scratch / (case + ".pv"),
                logdir / (name + ".log"),
                timeout,
            )
            check_output(output, TAIL, verdicts, verdicts.count("false"))
            print("sensitivity " + name + " passed", flush=True)
    print(
        "Beacon boundary: 10 replicated results, 25 retry tails, 1 single-preparation edge, 4 reconstructed sensitivity controls",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverif", default="proverif")
    parser.add_argument("--logdir", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=300)
    args = parser.parse_args()
    args.logdir.mkdir(parents=True, exist_ok=True)
    check(args.proverif, args.logdir, args.timeout)


if __name__ == "__main__":
    main()
