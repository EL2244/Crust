// Usage: go run . > ../go.vec
// Prints go.vec: key derivation and export with crypto/hpke, on inputs from math/rand's generator with seed 9180.
package main

import (
	"crypto/hpke"
	"encoding/hex"
	"fmt"
	"math/big"
	"math/rand"
)

func must[T any](x T, err error) T {
	if err != nil {
		panic(err)
	}
	return x
}

func main() {
	rng := rand.New(rand.NewSource(9180))
	random := func(n int) []byte { b := make([]byte, n); rng.Read(b); return b }
	// The first candidate for this input is not below the order of P-256.
	rejected := must(hex.DecodeString("000000000000000000000000000000000000000000000003000000000eb8afd8"))
	for _, c := range []struct{ kem, nsk int }{{16, 32}, {17, 48}, {18, 66}, {32, 32}} {
		kem := must(hpke.NewKEM(uint16(c.kem)))
		for i, kdf := range []int{1, 2, 3} {
			ikmE, ikmR, info, context := random(c.nsk), random(c.nsk+7*i), random(5*i), random(9*i)
			if c.kem == 16 && i == 0 {
				ikmE, ikmR = rejected, rejected
			}
			e, r := must(kem.DeriveKeyPair(ikmE)), must(kem.DeriveKeyPair(ikmR))
			enc, pkR := e.PublicKey().Bytes(), r.PublicKey().Bytes()
			fmt.Printf("GenerateKeyPair %d x%x => x%x x%x\n", c.kem, ikmE, must(e.Bytes()), enc)
			if c.kem < 32 {
				fmt.Printf("DeriveKeyPair %d x%x => %d x%x\n", c.kem, ikmR, new(big.Int).SetBytes(must(r.Bytes())), pkR)
			}
			aead := []int{2, 65535, 3}[i]
			recipient := must(hpke.NewRecipient(enc, r, must(hpke.NewKDF(uint16(kdf))), must(hpke.NewAEAD(uint16(aead))), info))
			L := []int{1, 97, 65}[i]
			fmt.Printf("SendExport %d %d %d 0 x%x x%x x x x x%x x%x %d => x%x x%x\n", c.kem, kdf, aead, pkR, info, ikmE,
				context, L, enc, must(recipient.Export(string(context), L)))
		}
	}
}
