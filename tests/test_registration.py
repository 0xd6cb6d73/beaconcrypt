from beaconcrypt import BeaconCryptBeacon, BeaconCryptServer


def register_beacon(
    server: BeaconCryptServer,
    beacon: BeaconCryptBeacon,
) -> bytes | None:
    message = bytes([0xFF]) * 32
    phase_1 = beacon.generate_registration()
    assert phase_1 is not None
    reg_out = server.register_beacon(phase_1, message)
    assert reg_out is not None
    assert reg_out.key_id() > 0
    phase2 = beacon.process_initial_message(reg_out.serialized())
    assert phase2 is not None
    assert phase2 == message
    return phase2


def test_register():
    server = BeaconCryptServer(0, None, None)
    server_pk = server.id_pk()
    beacon = BeaconCryptBeacon(0, server_pk, server.mldsa_public_key())

    assert register_beacon(server, beacon) is not None


def test_register_without_initial_message():
    server = BeaconCryptServer(0, None, None)
    server_pk = server.id_pk()
    beacon = BeaconCryptBeacon(0, server_pk, server.mldsa_public_key())

    phase_1 = beacon.generate_registration()
    assert phase_1 is not None
    reg_out = server.register_beacon(phase_1, None)
    assert reg_out is not None
    assert reg_out.key_id() == 1

    phase_2 = beacon.process_initial_message(reg_out.serialized())
    # `register_beacon` insert a single 0xFF byte if no initial message is provided to satisfy the upstream specification's requirement
    # this allows the beacon to check that keychain derivation is correct
    assert phase_2 == b"\xff"


def test_registration_v3_has_four_request_fields_and_server_signature():
    server = BeaconCryptServer(0, None, None)
    beacon = BeaconCryptBeacon(0, server.id_pk(), server.mldsa_public_key())

    request = beacon.generate_registration()
    assert request is not None
    assert request[:3] == b"\x86\x03\x00"
    assert len(request) == 1490

    response = server.register_beacon(request, b"signed CBOR response")
    assert response is not None
    encoded_response = response.serialized()
    assert encoded_response[:3] == b"\x88\x03\x01"
    assert encoded_response[-3312:-3309] == b"\x59\x0c\xed"
    assert beacon.process_initial_message(encoded_response) == b"signed CBOR response"

    frame = beacon.encrypt_message_to_server(b"established frame")
    assert frame is not None
    assert frame[:3] == b"\x85\x01\x02"
    assert server.decrypt_beacon_message(frame) == b"established frame"


def test_invalid_cbor_request_signed_pq_key_does_not_consume_registration():
    server = BeaconCryptServer(0, None, None)
    beacon = BeaconCryptBeacon(0, server.id_pk(), server.mldsa_public_key())
    request = beacon.generate_registration()
    assert request is not None
    damaged = request[:-1] + bytes([request[-1] ^ 1])

    assert server.register_beacon(damaged, b"initial") is None
    response = server.register_beacon(request, b"initial")
    assert response is not None
    assert beacon.process_initial_message(response.serialized()) == b"initial"


def test_unauthenticated_responses_leave_the_registration_pending():
    server = BeaconCryptServer(0, None, None)
    beacon = BeaconCryptBeacon(0, server.id_pk(), server.mldsa_public_key())
    request = beacon.generate_registration()
    assert request is not None
    response = server.register_beacon(request, b"initial")
    assert response is not None
    encoded_response = response.serialized()
    # The signature is the final response field, so this keeps the encoding valid.
    damaged = encoded_response[:-1] + bytes([encoded_response[-1] ^ 1])

    for candidate in (b"not a response", damaged):
        assert beacon.process_initial_message(candidate) is None
        assert beacon.encrypt_message_to_server(b"pending") is None

    assert beacon.process_initial_message(encoded_response) == b"initial"
    assert beacon.process_initial_message(encoded_response) is None


def test_server_from_seed_uses_stable_identity():
    seed = bytes([0]) * 32
    expected_pk = bytes.fromhex(
        "3b6a27bcceb6a42d62a3a8d02a6f0d73653215771de243a63ac048a18b59da29"
    )

    mldsa_seed = bytes([1]) * 32
    server_a = BeaconCryptServer(0, seed, mldsa_seed)
    server_b = BeaconCryptServer(0, seed, mldsa_seed)

    assert server_a.id_pk() == server_b.id_pk() == expected_pk
    assert len(server_a.mldsa_public_key()) == 1952
    assert server_a.mldsa_public_key() == server_b.mldsa_public_key()
    different_mldsa = BeaconCryptServer(0, seed, bytes([2]) * 32)
    assert different_mldsa.id_pk() == expected_pk
    assert different_mldsa.mldsa_public_key() != server_a.mldsa_public_key()


def test_malformed_registration_is_rejected():
    server = BeaconCryptServer(0, None, None)

    assert server.register_beacon(b"not a registration", b"initial") is None


def test_beacon_rejects_wrong_mldsa_response_with_the_same_ed25519_identity():
    ed_seed = bytes([3]) * 32
    expected_server = BeaconCryptServer(0, ed_seed, bytes([4]) * 32)
    wrong_server = BeaconCryptServer(0, ed_seed, bytes([5]) * 32)
    beacon = BeaconCryptBeacon(
        0, expected_server.id_pk(), expected_server.mldsa_public_key()
    )

    phase_1 = beacon.generate_registration()
    assert phase_1 is not None
    correct_response = expected_server.register_beacon(phase_1, b"expected server")
    assert correct_response is not None
    wrong_response = wrong_server.register_beacon(phase_1, b"wrong server")
    assert wrong_response is not None
    assert beacon.process_initial_message(wrong_response.serialized()) is None
    # The wrong ML-DSA signature fails before authentication, so the registration stays pending.
    assert (
        beacon.process_initial_message(correct_response.serialized())
        == b"expected server"
    )
