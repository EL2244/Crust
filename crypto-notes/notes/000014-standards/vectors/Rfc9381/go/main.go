// Usage: go run . > ../go.vec
// Writes go.vec. The inputs come from SHA-512 in counter mode, and from torsion.txt: keys, inputs and proofs in which
// the key or Gamma has a component of small order.
package main

import (
	"crypto/sha512"
	"fmt"
	"math/big"
	"os"
	"slices"

	"github.com/oasisprotocol/curve25519-voi/primitives/ed25519"
	"github.com/oasisprotocol/curve25519-voi/primitives/ed25519/extra/ecvrf"
)

const suite = "ECVRF-EDWARDS25519-SHA512-ELL2"

var counter int

func random(n int) []byte {
	counter++
	h := sha512.Sum512([]byte(fmt.Sprint(counter)))
	return h[:n]
}

func show(b []byte) string {
	if b == nil {
		return "fail"
	}
	return fmt.Sprintf("x%x", b)
}

func reversed(b []byte) []byte {
	b = slices.Clone(b)
	slices.Reverse(b)
	return b
}

func check(pk, alpha, pi []byte) {
	_, beta := ecvrf.Verify(pk, pi, alpha)
	fmt.Printf("verify-%s x%x x%x x%x => %s\n", suite, pk, alpha, pi, show(beta))
	beta, _ = ecvrf.ProofToHash(pi)
	fmt.Printf("hash-%s x%x => %s\n", suite, pi, show(beta))
}

func main() {
	order, _ := new(big.Int).SetString("1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16)
	for i := 0; i < 30; i++ {
		seed, alpha := random(32), random(i)
		sk := ed25519.NewKeyFromSeed(seed)
		pk, pi := sk[32:], ecvrf.Prove(sk, alpha)
		fmt.Printf("prove-%s x%x x%x x => x%x\n", suite, seed, alpha, pi)
		check(pk, alpha, pi)
		changed := slices.Clone(pi)
		changed[2*i] ^= 1 << (i % 8)
		check(pk, alpha, changed)
		s := new(big.Int).SetBytes(reversed(pi[48:]))
		check(pk, alpha, append(pi[:48:48], reversed(s.Add(s, order).FillBytes(make([]byte, 32)))...))
		check(pk, alpha, ecvrf.Prove_v10(sk, alpha))
	}
	// Small ordinates and those near p as Gamma, reduced or not, with both signs.
	sk := ed25519.NewKeyFromSeed(random(32))
	p, _ := new(big.Int).SetString("7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed", 16)
	for y := int64(-1); y < 19; y++ {
		for _, base := range []*big.Int{p, new(big.Int)} {
			for sign := uint(0); sign < 2 && (y >= 0 || base == p); sign++ {
				n := new(big.Int).Add(base, big.NewInt(y))
				gamma := reversed(n.SetBit(n, 255, sign).FillBytes(make([]byte, 32)))
				check(sk[32:], nil, append(gamma, ecvrf.Prove(sk, nil)[32:]...))
			}
		}
	}
	file, _ := os.Open("torsion.txt")
	for {
		var pk, alpha, pi []byte
		if _, err := fmt.Fscanf(file, "%x %x %x\n", &pk, &alpha, &pi); err != nil {
			break
		}
		check(pk, alpha, pi)
	}
}
