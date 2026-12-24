// Usage: java -cp bcprov-jdk18on-1.87.jar Ascon.java > ../bouncycastle.vec (Bouncy Castle 1.87, JDK 21)
// Writes vectors by Bouncy Castle, on inputs from the linear congruential generator of java.util.Random.
import java.util.*;
import org.bouncycastle.crypto.*;
import org.bouncycastle.crypto.digests.*;
import org.bouncycastle.crypto.engines.AsconAEAD128;
import org.bouncycastle.crypto.params.*;

class Ascon {
    static Random rng = new Random(232);
    static byte[] bytes(int n) { byte[] b = new byte[n]; rng.nextBytes(b); return b; }
    static String x(byte[] b) { return "x" + HexFormat.of().formatHex(b); }
    static String string(byte[] b) { return x(b) + " " + 8 * b.length; }
    static byte[] xof(Xof f, byte[] m, int n) { byte[] o = new byte[n]; f.update(m, 0, m.length); f.doFinal(o, 0, n); return o; }

    public static void main(String[] args) throws Exception {
        for (int i = 0; i < 40; i++) {
            byte[] k = bytes(16), n = bytes(16), a = bytes(i % 2 * 16 + rng.nextInt(3) * rng.nextInt(17)), m = bytes(rng.nextInt(60)), z = bytes(rng.nextInt(257));
            int t = 16, l = 1 + rng.nextInt(80);
            AsconAEAD128 e = new AsconAEAD128();
            e.init(true, new AEADParameters(new KeyParameter(k), 8 * t, n, a));
            byte[] out = new byte[m.length + t], md = new byte[32];
            e.doFinal(out, e.processBytes(m, 0, m.length, out, 0));
            byte[] c = Arrays.copyOf(out, m.length), tag = Arrays.copyOfRange(out, m.length, out.length);
            String head = x(k) + " " + x(n) + " " + string(a) + " ";
            System.out.println("Ascon-AEAD128.enc " + head + string(m) + " " + 8 * t + " => " + x(c) + " " + x(tag));
            System.out.println("Ascon-AEAD128.dec " + head + string(c) + " " + string(tag) + " => " + x(m));
            AsconHash256 h = new AsconHash256();
            h.update(m, 0, m.length);
            h.doFinal(md, 0);
            System.out.println("Ascon-Hash256 " + string(m) + " => " + x(md));
            System.out.println("Ascon-XOF128 " + string(m) + " " + 8 * l + " => " + x(xof(new AsconXof128(), m, l)));
            System.out.println("Ascon-CXOF128 " + string(m) + " " + 8 * l + " " + string(z) + " => " + x(xof(new AsconCXof128(z), m, l)));
        }
    }
}
