// Usage: go run . > ../go.vec
// Prints go.vec: suites, mappings and expanders on pseudorandom inputs.
package main

import (
	"crypto"
	_ "crypto/sha256"
	_ "crypto/sha512"
	"fmt"
	"math/big"
	"math/rand"
	"strings"

	"github.com/cloudflare/circl/ecc/bls12381"
	"github.com/cloudflare/circl/expander"
	"github.com/cloudflare/circl/group"
	"github.com/cloudflare/circl/xof"
	bls "github.com/consensys/gnark-crypto/ecc/bls12-381"
	"github.com/consensys/gnark-crypto/ecc/bn254"
	bnfp "github.com/consensys/gnark-crypto/ecc/bn254/fp"
	"github.com/consensys/gnark-crypto/ecc/secp256k1"
	kfp "github.com/consensys/gnark-crypto/ecc/secp256k1/fp"
)

// The generator of math/rand.
var r = rand.New(rand.NewSource(9380))

func bytes(min, max int) []byte {
	b := make([]byte, min+r.Intn(max-min+1))
	r.Read(b)
	return b
}

// numbers cuts b into parts of n bytes and prints them in the given order.
func numbers(b []byte, n int, order ...int) string {
	var s []string
	for _, i := range order {
		s = append(s, new(big.Int).SetBytes(b[n*i:n*i+n]).String())
	}
	return strings.Join(s, " ")
}

type number interface{ BigInt(*big.Int) *big.Int }

func show(xs ...number) string {
	var s []string
	for _, x := range xs {
		s = append(s, x.BigInt(new(big.Int)).String())
	}
	return strings.Join(s, " ")
}

func main() {
	for i := 0; i < 4; i++ {
		msg, dst := bytes(0, 60), bytes(1, 40)
		line := func(op, out string) { fmt.Printf("%s x%x x%x => %s\n", op, dst, msg, out) }
		for _, c := range []struct {
			name string
			g    group.Group
		}{{"P256_XMD:SHA-256", group.P256}, {"P384_XMD:SHA-384", group.P384}, {"P521_XMD:SHA-512", group.P521}} {
			ro, _ := c.g.HashToElement(msg, dst).MarshalBinary()
			nu, _ := c.g.HashToElementNonUniform(msg, dst).MarshalBinary()
			line(c.name+"_SSWU_RO_", numbers(ro[1:], len(ro)/2, 0, 1))
			line(c.name+"_SSWU_NU_", numbers(nu[1:], len(nu)/2, 0, 1))
		}
		e, _ := group.Ristretto255.HashToElement(msg, dst).MarshalBinary()
		line("ristretto255", fmt.Sprintf("x%x", e))
		var p bls12381.G1
		var q bls12381.G2
		p.Hash(msg, dst)
		line("BLS12381G1_XMD:SHA-256_SSWU_RO_", numbers(p.Bytes(), 48, 0, 1))
		p.Encode(msg, dst)
		line("BLS12381G1_XMD:SHA-256_SSWU_NU_", numbers(p.Bytes(), 48, 0, 1))
		q.Hash(msg, dst)
		line("BLS12381G2_XMD:SHA-256_SSWU_RO_", numbers(q.Bytes(), 48, 1, 0, 3, 2))
		g2, _ := bls.EncodeToG2(msg, dst)
		line("BLS12381G2_XMD:SHA-256_SSWU_NU_", show(&g2.X.A0, &g2.X.A1, &g2.Y.A0, &g2.Y.A1))

		n := r.Intn(300)
		fmt.Printf("xmd-SHA-384 x%x x%x %d => x%x\n", msg, dst, n, expander.NewExpanderMD(crypto.SHA384, dst).Expand(msg, uint(n)))
		fmt.Printf("xof-SHAKE256 x%x x%x %d => x%x\n", msg, dst, n, expander.NewExpanderXOF(xof.SHAKE256, 256, dst).Expand(msg, uint(n)))

		// The Shallue-van de Woestijne mapping, which no suite uses, with Z = 1. The first input is 0.
		var u, minus kfp.Element
		var v bnfp.Element
		var w, b, xi bn254.E2
		u.SetBytes(msg[:len(msg)*min(i, 1)])
		v.SetBytes(msg[:len(msg)*min(i, 1)])
		w.A0, w.A1 = v, *new(bnfp.Element).SetBytes(dst[:len(dst)*min(i, 1)])
		k := secp256k1.MapToCurve1(&u)
		fmt.Println("svdw-1", kfp.Modulus(), show(minus.SetInt64(-1)), "0 7 1", show(&u), "=>", show(&k.X, &k.Y, &k.X, &k.Y))
		g := bn254.MapToCurve1(&v)
		one := show(new(bnfp.Element).SetInt64(-1))
		fmt.Println("svdw-1", bnfp.Modulus(), one, "0 3 1", show(&v), "=>", show(&g.X, &g.Y, &g.X, &g.Y))
		xi.SetString("9", "1")
		b.SetString("3", "0")
		b.Div(&b, &xi)
		h := bn254.MapToCurve2(&w)
		out := show(&h.X.A0, &h.X.A1, &h.Y.A0, &h.Y.A1)
		fmt.Println("svdw-2", bnfp.Modulus(), one, "9 1 0 0", show(&b.A0, &b.A1), "1 0", show(&w.A0, &w.A1), "=>", out, out)
	}
}
