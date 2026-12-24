// Usage: go run . > ../circl.vec
// Writes circl.vec: runs of the protocol for each variant on new keys.
package main

import (
	"bytes"
	"crypto/rand"
	"crypto/rsa"
	"fmt"
	"io"
	"math/big"

	"github.com/cloudflare/circl/blindsign/blindrsa"
)

func must[T any](x T, err error) T {
	if err != nil {
		panic(err)
	}
	return x
}

func main() {
	variants := map[string]blindrsa.Variant{
		"PSS-Randomized": blindrsa.SHA384PSSRandomized, "PSSZERO-Randomized": blindrsa.SHA384PSSZeroRandomized,
		"PSS-Deterministic": blindrsa.SHA384PSSDeterministic, "PSSZERO-Deterministic": blindrsa.SHA384PSSZeroDeterministic,
	}
	for _, bits := range []int{1024, 1025, 1031, 2048} {
		sk := must(rsa.GenerateKey(rand.Reader, bits))
		for name, v := range variants {
			client, signer := must(blindrsa.NewClient(v, &sk.PublicKey)), blindrsa.NewSigner(sk)
			msg := make([]byte, bits%97)
			rand.Read(msg)
			input := must(client.Prepare(rand.Reader, msg))
			prefix := make([]byte, 32)
			copy(prefix, input[:len(input)-len(msg)])
			var drawn bytes.Buffer
			blinded, state, err := client.Blind(io.TeeReader(rand.Reader, &drawn), input)
			must(0, err)
			blindSig := must(signer.BlindSign(blinded))
			sig := must(client.Finalize(state, blindSig))
			salt := drawn.Bytes()[:map[byte]int{'-': 48, 'Z': 0}[name[3]]]
			r := new(big.Int).ModInverse(new(big.Int).SetBytes(sig), sk.N)
			r.Mul(r, new(big.Int).SetBytes(blindSig)).Mod(r, sk.N)
			inv := new(big.Int).ModInverse(r, sk.N)
			fmt.Printf("Blind-%s %d %d x%x x%x %d => x%x %d\n", name, sk.N, sk.E, input, salt, r, blinded, inv)
			fmt.Printf("BlindSign %d %d x%x %d %d => x%x\n", sk.N, sk.E, blinded, sk.N, sk.D, blindSig)
			fmt.Printf("protocol-%s %d %d x%x x%x x%x %d %d %d => x%x x%x\n", name, sk.N, sk.E, msg, prefix, salt, r, sk.N, sk.D, input, sig)
		}
	}
}
