// SPDX-License-Identifier: 0BSD

package beaconcrypt

import (
	"bytes"
	"testing"
)

func TestRejectedResponsesLeaveRegistrationPending(t *testing.T) {
	server := newServer(t)
	serverPK, err := server.IdentityPK()
	if err != nil {
		t.Fatal(err)
	}
	beacon := newBeacon(t, server, serverPK)
	phase1, err := beacon.GenerateRegistration()
	if err != nil {
		t.Fatal(err)
	}
	response, err := server.RegisterBeacon(phase1, []byte("genuine"))
	if err != nil {
		t.Fatal(err)
	}
	// The signature is the final response field, so this keeps the encoding valid.
	forged := bytes.Clone(response.Serialized)
	forged[len(forged)-1] ^= 1

	for _, candidate := range [][]byte{[]byte("not a response"), forged} {
		if plaintext, err := beacon.ProcessInitialMessage(candidate); err == nil || plaintext != nil {
			t.Fatal("beacon accepted an unauthenticated registration response")
		}
		if _, err := beacon.EncryptToServer([]byte("pending")); err == nil {
			t.Fatal("pending beacon encrypted before registration completed")
		}
	}
	plaintext, err := beacon.ProcessInitialMessage(response.Serialized)
	if err != nil || !bytes.Equal(plaintext, []byte("genuine")) {
		t.Fatalf("genuine response after rejections: %q %v", plaintext, err)
	}
	if _, err := beacon.ProcessInitialMessage(response.Serialized); err == nil {
		t.Fatal("completed registration accepted a second response")
	}
}
