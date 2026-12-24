// Usage: go run . > ../go.vec (the keys are new in each run)
// Answers the ClientHello of Go's TLS client with a ServerHello whose keys are known, and prints the secrets
// that the client logs.
package main

import (
	"bytes"
	"crypto/ecdh"
	"crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/rand"
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"strings"
)

func must[T any](x T, err error) T {
	if err != nil {
		panic(err)
	}
	return x
}

func vec(n int, s []byte) []byte {
	l := []byte{byte(len(s) >> 16), byte(len(s) >> 8), byte(len(s))}
	return append(l[3-n:], s...)
}

func join(s ...[]byte) []byte { return bytes.Join(s, nil) }

func main() {
	for i := 0; i < 6; i++ {
		group := []tls.CurveID{tls.X25519MLKEM768, tls.SecP256r1MLKEM768, tls.SecP384r1MLKEM1024}[i%3]
		curve, n, total := []ecdh.Curve{ecdh.X25519(), ecdh.P256(), ecdh.P384()}[i%3], []int{32, 65, 97}[i%3], []int{1216, 1249, 1665}[i%3]
		var log bytes.Buffer
		a, b := net.Pipe()
		done := make(chan error)
		go func() {
			done <- tls.Client(a, &tls.Config{ServerName: "x", KeyLogWriter: &log, CurvePreferences: []tls.CurveID{group}}).Handshake()
		}()
		header := make([]byte, 5)
		must(io.ReadFull(b, header))
		hello := make([]byte, int(header[3])<<8+int(header[4]))
		must(io.ReadFull(b, hello))
		id := []byte{byte(group >> 8), byte(group)}
		at := bytes.Index(hello, join(id, []byte{byte(total >> 8), byte(total)})) + 4
		share := hello[at : at+total]
		ek, peer := share[n:], share[:n]
		if i%3 == 0 {
			ek, peer = share[:total-n], share[total-n:]
		}
		key, m := must(curve.GenerateKey(rand.Reader)), make([]byte, 32)
		rand.Read(m)
		var K, c []byte
		var err error
		if i%3 == 2 {
			K, c, err = mlkemtest.Encapsulate1024(must(mlkem.NewEncapsulationKey1024(ek)), m)
		} else {
			K, c, err = mlkemtest.Encapsulate768(must(mlkem.NewEncapsulationKey768(ek)), m)
		}
		z := must(key.ECDH(must(curve.NewPublicKey(peer))))
		reply, secret := join(key.PublicKey().Bytes(), must(c, err)), join(z, K)
		if i%3 == 0 {
			reply, secret = join(c, key.PublicKey().Bytes()), join(K, z)
		}
		suite := byte(1 + i%2)
		extensions := join([]byte{0, 43, 0, 2, 3, 4, 0, 51}, vec(2, join(id, vec(2, reply))))
		body := join([]byte{3, 3}, m, hello[38:39+hello[38]], []byte{0x13, suite, 0}, vec(2, extensions))
		answer := join([]byte{2}, vec(3, body))
		go io.Copy(io.Discard, b)
		must(b.Write(join([]byte{22, 3, 3}, vec(2, answer))))
		b.Write([]byte{23, 3, 3, 0, 1, 0})
		<-done
		f := strings.Fields(log.String())
		fmt.Printf("server %d x%x x%x x%x x%x => x%s x%s\n", 0x1300+int(suite), key.Bytes(), m, hello, answer, f[2], f[5])
		fmt.Printf("server-secret %d x%x x%x x%x => x%x x%x\n", group, key.Bytes(), m, share, reply, secret)
	}
}
