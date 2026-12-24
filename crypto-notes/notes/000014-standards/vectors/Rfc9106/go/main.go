// Usage: go run . > ../go.vec
// Prints go.vec: short salts, many lanes, long tags and segments of more than 128 blocks,
// with inputs from math/rand.
package main

import (
	"fmt"
	"math/rand"

	"golang.org/x/crypto/argon2"
)

func main() {
	r := rand.New(rand.NewSource(9106))
	for _, c := range [][5]uint32{ // length of S, p, T, m, t
		{0, 1, 4, 8, 1}, {1, 2, 63, 23, 2}, {7, 3, 128, 35, 1}, {3, 17, 33, 140, 1}, {0, 1, 1024, 11, 2},
		{5, 1, 1100, 12, 4}, {2, 1, 16, 512, 1}, {4, 1, 16, 519, 1}} {
		P, S := make([]byte, r.Intn(20)), make([]byte, c[0])
		r.Read(P)
		r.Read(S)
		for y, f := range []func([]byte, []byte, uint32, uint32, uint8, uint32) []byte{argon2.Key, argon2.IDKey} {
			fmt.Printf("Argon2 x%x x%x %d %d %d %d %d => x%x\n", P, S, c[1], c[2], c[3], c[4], y+1,
				f(P, S, c[4], c[3], uint8(c[1]), c[2]))
		}
	}
}
