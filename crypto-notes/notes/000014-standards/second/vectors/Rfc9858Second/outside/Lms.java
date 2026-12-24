// Usage: java -cp bcprov-jdk18on-1.87.jar Lms.java > ../bouncycastle.vec (Bouncy Castle 1.87, JDK 21)
// Writes vectors on pseudorandom inputs by Bouncy Castle. With a file, it gives its verdicts on that file's HSS signatures.
import java.nio.file.*;
import java.security.SecureRandom;
import java.util.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.*;

class Lms {
    // The inputs come from java.util.Random with a fixed seed.
    static Random rng = new Random(8554);
    static byte[] bytes(int n) { byte[] b = new byte[n]; rng.nextBytes(b); return b; }
    static String x(byte[] b) { return "x" + HexFormat.of().formatHex(b); }
    static byte[] hex(String s) { return HexFormat.of().parseHex(s.substring(1)); }

    public static void main(String[] args) throws Exception {
        if (args.length > 0) {
            for (String line : Files.readAllLines(Path.of(args[0]))) {
                String[] f = line.split(" ");
                if (!f[0].equals("second.HSS.verify")) continue;
                String got;
                try {
                    HSSSigner v = new HSSSigner();
                    v.init(false, HSSPublicKeyParameters.getInstance(hex(f[1])));
                    got = v.verifySignature(hex(f[2]), hex(f[3])) ? "1" : "0";
                } catch (Exception e) { got = "0"; }
                System.out.println(f[5] + " " + got);
            }
            return;
        }
        for (int o = 1; o <= 16; o++) {
            int t = 5 + 5 * ((o - 1) / 4), q = rng.nextInt(32);
            LMSigParameters lms = LMSigParameters.getParametersForType(t);
            LMOtsParameters ots = LMOtsParameters.getParametersForType(o);
            byte[] I = bytes(16), seed = bytes(lms.getM()), m = bytes(rng.nextInt(70));
            LMSPrivateKeyParameters key = new LMSPrivateKeyParameters(lms, ots, q, I, 32, seed);
            byte[] pub = key.getPublicKey().getEncoded();
            LMSSigner s = new LMSSigner();
            s.init(true, key);
            byte[] sig = s.generateSignature(m);
            String head = t + " " + o + " " + x(I) + " " + x(seed);
            System.out.println("second.LMOTS.Params " + o + " x => " + ots.getN() + " " + ots.getW() + " " + ots.getP() + " "
                + ots.getLs() + " " + ots.getSigLen() + " " + EMPTY[(o - 1) / 4]);
            System.out.println("second.LMS.publicKey " + head + " => " + x(pub) + " " + x(Arrays.copyOfRange(pub, 24, pub.length)) + " 0");
            System.out.println("second.LMS.sign " + head + " " + q + " " + x(m) + " "
                + x(Arrays.copyOfRange(sig, 8, 8 + ots.getN())) + " => " + x(sig) + " " + key.getIndex());
        }
        for (int L : new int[] {2, 3, 8}) {
            LMSParameters[] levels = new LMSParameters[L];
            int family = rng.nextInt(4);
            for (int i = 0; i < L; i++)
                levels[i] = new LMSParameters(LMSigParameters.getParametersForType(5 + 5 * family),
                    LMOtsParameters.getParametersForType(4 * family + (L < 8 ? 3 + i % 2 : 4)));
            SecureRandom random = SecureRandom.getInstance("SHA1PRNG");
            random.setSeed(bytes(16));
            HSSPrivateKeyParameters key = HSSPrivateKeyParameters.generate(new HSSKeyGenerationParameters(levels, random));
            HSSSigner s = new HSSSigner();
            s.init(true, key);
            byte[] m = bytes(20), sig = null;
            for (int i = 0; i < 33; i++) sig = s.generateSignature(m);
            System.out.println("second.verify " + x(key.getPublicKey().getEncoded()) + " " + x(m) + " " + x(sig) + " => 1");
        }
    }

    static final String[] EMPTY = {"xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934c",
        "x46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f", "x46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82"};
}
