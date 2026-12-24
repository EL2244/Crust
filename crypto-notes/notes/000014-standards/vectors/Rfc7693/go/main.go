// Usage: go run -tags purego . > ../go.vec
// Prints go.vec: digests from saved states whose counters carry or wrap, with inputs from math/rand.
package main

import (
	"encoding"
	"fmt"
	"hash"
	"math/big"
	"math/rand"

	"golang.org/x/crypto/blake2b"
	"golang.org/x/crypto/blake2s"
)

func main() {
	r := rand.New(rand.NewSource(7693))
	random := func(n int) []byte { b := make([]byte, n); r.Read(b); return b }
	b, _ := blake2b.New512(nil)
	s, _ := blake2s.New256(nil)
	for w, d := range []hash.Hash{4: s, 8: b} {
		for n := 0; d != nil && n < 12; n++ {
			bb := 16 * w
			h, t, block, in := random(8*w), random(2*w), random(bb), random(1+r.Intn(bb))
			for i := 0; i < 2*w; i++ {
				if i < w-1 || n%3 == 0 {
					t[i] = 0xff
				}
			}
			t[w-1] = byte(256 - bb*(1+n%2))
			size := 1 + r.Intn(8*w)
			state := append(append(append([]byte{'b', '2', " sb"[w/4]}, h...), t...), byte(size))
			if err := d.(encoding.BinaryUnmarshaler).UnmarshalBinary(append(append(state, block...), byte(bb))); err != nil {
				panic(err)
			}
			d.Write(in)
			offset := new(big.Int).SetBytes(append(t[w:], t[:w]...))
			fmt.Printf("BLAKE2%c-resume %d x%x %v x%x x%x => x%x\n", state[2], size, h, offset, block, in, d.Sum(nil))
		}
	}
}
