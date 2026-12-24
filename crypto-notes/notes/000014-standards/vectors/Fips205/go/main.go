// Usage: go run . > ../circl.txt
// Prints keys and digests of signatures on inputs from Go's ChaCha8 generator, with empty and longest contexts and an empty message.
package main

import (
	"bytes"
	"crypto"
	"crypto/sha256"
	"fmt"
	"io"
	"math/rand/v2"

	"github.com/cloudflare/circl/sign/slhdsa"
	"github.com/cloudflare/circl/xof"
)

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

func main() {
	rng := rand.NewChaCha8([32]byte{205})
	draw := func(n int) []byte { b := make([]byte, n); io.ReadFull(rng, b); return b }
	for _, family := range []string{"SHA2", "SHAKE"} {
		for _, size := range []string{"128f", "192f", "256f", "128s", "192s", "256s"} {
			p := "SLH-DSA-" + family + "-" + size
			_, key, err := slhdsa.GenerateKey(rng, must(slhdsa.IDByName(p)))
			sk := must(must(key, err).MarshalBinary())
			n := len(sk) / 4
			fmt.Printf("%s.slh_keygen x%x x%x x%x => x%x x%x\n", p, sk[:n], sk[n:2*n], sk[2*n:3*n], sk, sk[2*n:])
			for i, arc := range []int{0, 1, 3, 11, 12} {
				if size[3] == 's' && i > 0 {
					break
				}
				m, ctx, r := draw(i*i*9), draw([]int{0, 255, 1, 0, 17}[i]), draw(n*(i%2))
				message, op, more := slhdsa.NewMessage(m), "slh_sign", ""
				if arc > 0 {
					ph := map[int]*slhdsa.PreHash{
						1: must(slhdsa.NewPreHashWithHash(crypto.SHA256)), 3: must(slhdsa.NewPreHashWithHash(crypto.SHA512)),
						11: must(slhdsa.NewPreHashWithXof(xof.SHAKE128)), 12: must(slhdsa.NewPreHashWithXof(xof.SHAKE256))}[arc]
					ph.Write(m)
					message, op, more = must(ph.BuildMessage()), "hash_slh_sign", fmt.Sprint(" ", arc)
				}
				sig := must(slhdsa.SignDeterministic(&key, message, ctx))
				if len(r) > 0 {
					sig = must(slhdsa.SignRandomized(&key, bytes.NewReader(r), message, ctx))
				}
				fmt.Printf("%s.%s# x%x x%x%s x%x x%x => x%x\n", p, op, m, ctx, more, sk, r, sha256.Sum256(sig))
			}
		}
	}
}
