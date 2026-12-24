// Usage: sed -n '/import java.math/,/^  .. ==/p' rfc6979.txt | grep -v '^Pornin\|^RFC 6979' > DeterministicDSA.java
// && javac *.java && java Lines > ../java.vec (the code of RFC 6979, A.3, and JDK 21)
import java.math.BigInteger;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.Random;

/** Prints the signatures that the class of A.3 gives for random keys, drawn with java.util.Random. */
public class Lines {
    public static void main(String[] args) {
        Random rng = new Random(6979);
        String[] hashes = {"SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512"};
        int[] sizes = {8, 9, 15, 16, 17, 159, 160, 161, 163, 255, 257, 383, 385, 409, 511, 513, 521};
        for (int i = 0; i < 170; i++) {
            BigInteger q = BigInteger.probablePrime(sizes[i % sizes.length], rng), c = BigInteger.valueOf(rng.nextInt(999)), p;
            do p = (c = c.add(BigInteger.ONE)).multiply(q).add(BigInteger.ONE); while (!p.isProbablePrime(40));
            BigInteger g = BigInteger.TWO.modPow(c, p), x = new BigInteger(q.bitLength() + 9, rng).mod(q);
            if (g.equals(BigInteger.ONE) || x.signum() == 0) continue;
            byte[] h = new byte[rng.nextInt(70)];
            rng.nextBytes(h);
            String hash = hashes[rng.nextInt(5)];
            DeterministicDSA d = new DeterministicDSA(hash);
            d.setPrivateKey(p, q, g, x);
            byte[] der = d.signHash(h);
            int at = der[1] < 0 ? 5 : 4, end = at + der[at - 1];
            System.out.printf("pair-DSA-%s %s %s %s %s x%s => %s %s%n", hash, p, q, g, x, HexFormat.of().formatHex(h),
                new BigInteger(Arrays.copyOfRange(der, at, end)), new BigInteger(Arrays.copyOfRange(der, end + 2, der.length)));
        }
    }
}
