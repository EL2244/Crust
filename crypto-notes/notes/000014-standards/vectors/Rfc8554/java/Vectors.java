// Usage: java -cp bcprov-jdk18on-1.87.jar Vectors.java 8554|9858 short|long > ../../RfcNNNN/java-short|long.vec
// and … Vectors.java 8554 mixed | sed 's/^/mixed./' > ../java-mixed.vec (Bouncy Castle 1.87, JDK 21)
// One-time keys come from a seed as in Appendix A. A verdict on an edit is printed only if the JDK's verifier, where it
// knows the parameter sets, gives the same. Other edits are listed on the error stream. The internal classes for LM-OTS
// leave lengths to their callers, so that the verdict on an appended byte is taken from the text.
import java.lang.reflect.*;
import java.security.*;
import java.security.spec.X509EncodedKeySpec;
import java.util.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.*;
import org.bouncycastle.crypto.signers.lms.LMSSignature;
import org.bouncycastle.util.Encodable;

public class Vectors {
    // All random inputs come from java.util.Random with a fixed seed.
    static final Random rng = new Random(8554);
    static final SecureRandom secure = new SecureRandom() { public void nextBytes(byte[] b) { rng.nextBytes(b); } };
    static final String P = "org.bouncycastle.crypto.signers.lms.";

    static String x(byte[] b) { return "x" + HexFormat.of().formatHex(b); }
    static byte[] random(int n) { byte[] b = new byte[n]; rng.nextBytes(b); return b; }
    static byte[] part(byte[] b, int i, int j) { return Arrays.copyOfRange(b, i, j); }
    static byte[] u32(long v) { return new byte[] {(byte) (v >> 24), (byte) (v >> 16), (byte) (v >> 8), (byte) v}; }
    static byte[] cat(byte[]... xs) {
        var out = new java.io.ByteArrayOutputStream();
        for (byte[] b : xs) out.writeBytes(b);
        return out.toByteArray();
    }
    static Object call(Object target, String name, Object... args) throws Exception {
        Class<?> c = target instanceof String s ? Class.forName(P + s) : target.getClass();
        for (Executable m : name == null ? c.getDeclaredConstructors() : c.getDeclaredMethods())
            if ((name == null || m.getName().equals(name)) && m.getParameterCount() == args.length) {
                m.setAccessible(true);
                try { return m instanceof Method f ? f.invoke(target, args) : ((Constructor<?>) m).newInstance(args); }
                catch (IllegalArgumentException otherTypes) { }
            }
        throw new NoSuchMethodException(name);
    }

    interface Verifier { boolean verify(byte[] pub, byte[] sig, byte[] msg) throws Exception; }
    static final Verifier OTS = (pub, sig, msg) -> (Boolean) call("LM_OTS", "lm_ots_validate_signature",
        call("LMOtsPublicKey", "getInstance", pub), call("LMOtsSignature", "getInstance", sig), msg, false);
    static final Verifier LMS = (pub, sig, msg) -> {
        var v = new LMSSigner();
        v.init(false, LMSPublicKeyParameters.getInstance(pub));
        return v.verifySignature(msg, sig);
    };
    static final Verifier HSS = (pub, sig, msg) -> {
        var v = new HSSSigner();
        v.init(false, HSSPublicKeyParameters.getInstance(pub));
        return v.verifySignature(msg, sig);
    };
    static final Verifier JDK = (pub, sig, msg) -> {
        byte[] algorithm = HexFormat.of().parseHex("300d060b2a864886f70d0109100311");
        byte[] bits = cat(new byte[] {3, (byte) (pub.length + 1), 0}, pub);
        byte[] info = cat(new byte[] {0x30, (byte) (algorithm.length + bits.length)}, algorithm, bits);
        var v = Signature.getInstance("HSS/LMS", "SUN");
        v.initVerify(KeyFactory.getInstance("HSS/LMS", "SUN").generatePublic(new X509EncodedKeySpec(info)));
        v.update(msg);
        return v.verify(sig);
    };
    static int verdict(Verifier v, byte[][] a) {
        try { return v.verify(a[0], a[1], a[2]) ? 1 : 0; } catch (Throwable e) { return 0; }
    }

    // The four-byte fields begin at the given positions of the key and of the signature.
    static void edits(String op, byte[] pub, byte[] sig, byte[] msg, int[] keyFields, int[] sigFields, Verifier... vs) {
        byte[][] base = {pub, sig, msg};
        List<Object[]> list = new ArrayList<>();
        for (int which = 0; which < 3; which++) {
            int n = base[which].length;
            for (int i = 0; i < (which == 1 ? 6 : 2); i++) {
                int at = rng.nextInt(n);
                list.add(new Object[] {which, at, 1, new byte[] {(byte) (base[which][at] ^ 1 << rng.nextInt(8))}});
            }
            list.add(new Object[] {which, n, 0, new byte[1]});
            for (int keep : new int[] {0, 3, 4, 7, 8, 11, 12, n - 33, n - 1})
                if (keep >= 0 && keep < n && (which < 2 || keep == n - 1)) list.add(new Object[] {which, keep, n, new byte[0]});
            for (int at : which == 0 ? keyFields : which == 1 ? sigFields : new int[0]) {
                long v = part(base[which], at + 3, at + 4)[0] & 255;
                for (long w : new long[] {v + 1, v - 1, v + 32, v + 256, v + (1L << 31), 0, 0xffffffffL})
                    if (w != v) list.add(new Object[] {which, at, 4, u32(w)});
                if (which == 1) list.add(new Object[] {which, at + 3, n, new byte[0]});
                if (which == 1) list.add(new Object[] {which, at + 4, n, new byte[0]});
            }
        }
        String args = "", results = " " + verdict(vs[0], base);
        for (Object[] e : list) {
            int which = (int) e[0], i = (int) e[1], k = (int) e[2];
            byte[][] a = base.clone();
            a[which] = cat(part(a[which], 0, i), (byte[]) e[3], part(a[which], Math.min(i + k, a[which].length), a[which].length));
            String edit = " " + which + " " + i + " " + k + " " + x((byte[]) e[3]);
            if (Arrays.equals(a[which], base[which])) continue;
            int r = vs[0] == OTS && k == 0 ? 0 : verdict(vs[0], a);
            if (vs.length > 1 && r != verdict(vs[1], a) || r == 1) { System.err.println(op + edit + " " + r); continue; }
            args += edit;
            results += " " + r;
        }
        System.out.println(op + " " + x(pub) + " " + x(sig) + " " + x(msg) + args + " =>" + results);
    }

    static LMSParameters set(int lms, int ots) {
        return LMSParameters.create(LMSigParameters.getParametersForType(lms), LMOtsParameters.getParametersForType(ots));
    }
    static String key(LMSPrivateKeyParameters k) {
        return k.getSigParameters().getType() + " " + k.getOtsParameters().getType() + " " + secret(k);
    }
    static String secret(LMSPrivateKeyParameters k) { return x(k.getMasterSecret()) + " " + x(k.getI()); }
    static byte[] c(LMSPrivateKeyParameters k, byte[] sig) { return part(sig, 8, 8 + k.getOtsParameters().getN()); }

    static void oneTime(int ots, boolean keys) throws Exception {
        var o = LMOtsParameters.getParametersForType(ots);
        int n = o.getN(), p = o.getP();
        System.out.println("Table1 " + ots + " => " + n + " " + o.getW() + " " + p + " " + o.getLs() + " " + block(ots > 8));
        System.out.println("B " + n + " " + o.getW() + " => " + 8 * n / o.getW() + " " + (p - 8 * n / o.getW()) + " " + o.getLs() + " " + p);
        for (int i = 0; i < 4; i++) {
            byte[] S = i == 0 ? new byte[n] : random(n);
            System.out.println("LMOTS.Cksm " + ots + " " + x(S) + " => " + call("LM_OTS", "cksm", S, n, o));
        }
        if (!keys) return;
        byte[] seed = random(n), I = random(16), msg = random(rng.nextInt(80)), xs = {};
        int q = rng.nextInt(Integer.MAX_VALUE);
        Object sk = call("LMOtsPrivateKey", null, o, I, q, seed), derive = call(sk, "getDerivationFunction");
        for (int i = 0; i < p; i++) {
            byte[] xi = new byte[23 + n];
            call(derive, "setJ", i);
            call(derive, "deriveSeed", xi, false);
            xs = cat(xs, part(xi, 0, n));
        }
        byte[] pub = ((Encodable) call(sk, "generatePublicKey")).getEncoded();
        byte[] sig = ((Encodable) call("LM_OTS", "lm_ots_generate_signature", LMSigParameters.lms_sha256_n32_h5, sk,
            new byte[0][], msg, false)).getEncoded();
        String k = ots + " " + x(I) + " " + q + " " + x(xs);
        System.out.println("LMOTS.publicKey " + k + " => " + x(pub));
        System.out.println("LMOTS.sign " + k + " " + x(msg) + " " + x(part(sig, 4, 4 + n)) + " => " + x(sig));
        System.out.println("LMOTS.candidate " + ots + " " + x(sig) + " " + x(msg) + " " + x(I) + " " + q + " => " + x(part(pub, 24, 24 + n)));
        edits("LMOTS.verify", pub, sig, msg, new int[] {0, 20}, new int[] {0}, OTS);
    }
    static String block(boolean shake) { return (shake ? 136 : 64) + " " + (1L << 61); }

    static void tree(int lms, int ots, boolean build) throws Exception {
        var s = set(lms, ots);
        int h = s.getLMSigParam().getH(), n = s.getLMOTSParam().getN(), q = rng.nextInt(1 << h);
        var sk = new LMSPrivateKeyParameters(s.getLMSigParam(), s.getLMOTSParam(), q, random(16), 1 << h, random(s.getLMSigParam().getM()));
        byte[] msg = random(1 + rng.nextInt(80)), pub = sk.getPublicKey().getEncoded();
        var signer = new LMSSigner();
        signer.init(true, sk);
        byte[] sig = signer.generateSignature(msg);
        int end = 8 + n * (s.getLMOTSParam().getP() + 1);
        if (build) {
            System.out.println("LMS.keyPair " + key(sk) + " => " + x(pub) + " 0");
            System.out.println("LMS.iterative " + key(sk) + " => " + x(part(pub, 24, pub.length)));
            System.out.println("LMS.sign " + key(sk) + " " + q + " " + x(msg) + " " + x(c(sk, sig)) + " => " + x(sig) + " " + sk.getIndex());
        }
        for (int r : new int[] {1 << h, (2 << h) - 1, (1 << h) - 1, 1 << h - 1})
            System.out.println("LMS.T " + key(sk) + " " + r + " => " + x((byte[]) call(sk, "findT", r)));
        edits("LMS.verify", pub, sig, msg, new int[] {0, 4}, new int[] {0, 4, end}, LMS);
    }

    record State(List<LMSPrivateKeyParameters> keys, int[] q, byte[][] pub, byte[][] sig) {
        @SuppressWarnings("unchecked")
        static State of(HSSPrivateKeyParameters sk) throws Exception {
            var keys = new ArrayList<>((List<LMSPrivateKeyParameters>) call(sk, "getKeys"));
            var sigs = (List<LMSSignature>) call(sk, "getSig");
            int L = keys.size();
            var s = new State(keys, new int[L], new byte[L][], new byte[L][]);
            for (int i = 0; i < L; i++) {
                s.q[i] = keys.get(i).getIndex();
                s.pub[i] = keys.get(i).getPublicKey().getEncoded();
                s.sig[i] = i < L - 1 ? sigs.get(i).getEncoded() : new byte[0];
            }
            return s;
        }
        public String toString() {
            String s = "";
            for (int v : q) s += " " + v;
            for (byte[] v : pub) s += " " + x(v);
            return s + " " + x(cat(sig));
        }
    }

    // Signs count messages, and prints the signatures whose numbers are listed.
    static void hierarchy(int[][] sets, int count, Set<Integer> shown, boolean jdk) throws Exception {
        int L = sets.length;
        var sk = HSSPrivateKeyParameters.generate(new HSSKeyGenerationParameters(
            Arrays.stream(sets).map(s -> set(s[0], s[1])).toArray(LMSParameters[]::new), secure));
        byte[] pub = sk.getPublicKey().getEncoded();
        var signer = new HSSSigner();
        signer.init(true, sk);
        for (int number = 0; number < count; number++) {
            byte[] msg = random(1 + rng.nextInt(40)), sig;
            State before = number > 0 && shown.contains(number) ? State.of(sk) : null;
            try { sig = signer.generateSignature(msg); } catch (RuntimeException e) { sig = null; }
            if (!shown.contains(number)) continue;
            State after = State.of(sk);
            if (number == 0) {
                String line = "HSS.generateKeyPair " + L, C = "";
                for (int i = 0; i < L; i++) line += " " + key(after.keys.get(i));
                for (int i = 0; i < L - 1; i++) C += " " + x(c(after.keys.get(i), after.sig[i]));
                after.q[L - 1]--;
                System.out.println(line + C + " => " + x(pub) + after);
                int[] fields = {0, 4, 8, 4 + after.sig[0].length, 8 + after.sig[0].length};
                edits("HSS.verify", pub, sig, msg, new int[] {0, 4, 8}, L > 1 ? fields : part(fields), jdk ? new Verifier[] {HSS, JDK} : new Verifier[] {HSS});
                continue;
            }
            String line = "HSS.sign " + L, C = "";
            int used = 4;
            for (int i = 0; i < L; i++) {
                boolean same = Arrays.equals(before.pub[i], after.pub[i]), signed = i < L - 1 && !Arrays.equals(before.sig[i], after.sig[i]);
                line += " " + key(before.keys.get(i)) + " " + before.q[i] + " " + x(before.pub[i]) + " " + x(before.sig[i])
                    + " " + (same ? "fail fail" : secret(after.keys.get(i)));
                if (i < L - 1) { C += " " + (signed ? x(c(after.keys.get(i), after.sig[i])) : "fail"); used += after.sig[i].length + after.pub[i + 1].length; }
                else C += " " + x(sig == null ? random(after.keys.get(i).getOtsParameters().getN()) : c(after.keys.get(i), part(sig, used, sig.length)));
            }
            System.out.println(line + " " + x(msg) + C + " => " + (sig == null ? "fail" : x(sig) + after));
        }
    }
    // A chain of L keys, each of which signs the next.
    static void chain(int L, int[]... sets) throws Exception {
        byte[] msg = random(9), sig = {}, signed = msg;
        for (int i = 0; i < L; i++) {
            var sk = LMSPrivateKeyParameters.generate(set(sets[i % sets.length][0], sets[i % sets.length][1]), secure);
            var signer = new LMSSigner();
            signer.init(true, sk);
            sig = cat(signer.generateSignature(signed), i > 0 ? signed : new byte[0], sig);
            signed = sk.getPublicKey().getEncoded();
        }
        byte[][] a = {cat(u32(L), signed), cat(u32(L - 1), sig), msg};
        System.out.println("HSS.verify " + x(a[0]) + " " + x(a[1]) + " " + x(a[2]) + " => " + verdict(HSS, a));
    }
    static int[] part(int[] a) { return Arrays.copyOf(a, 3); }

    public static void main(String[] args) throws Exception {
        boolean first = args[0].equals("8554"), quick = args[1].equals("short");
        if (args[1].equals("mixed")) {
            tree(5, 7, true); tree(10, 3, true); chain(3, new int[] {5, 8}, new int[] {10, 4});
            hierarchy(new int[][] {{10, 7}, {10, 7}, {10, 7}}, 1025, Set.of(0, 32, 1024), false);
        } else if (first && quick) {
            for (int t = 1; t <= 4; t++) oneTime(t, t == 4);
            for (int t = 5; t <= 9; t++) table2(t);
            tree(5, 2, true); chain(8, new int[] {5, 4}); chain(9, new int[] {5, 4});
            hierarchy(new int[][] {{5, 3}}, 33, Set.of(0, 31, 32), true);
            hierarchy(new int[][] {{5, 3}, {5, 2}}, 1, Set.of(0), true);
        } else if (first) {
            for (int t = 1; t <= 3; t++) oneTime(t, true);
            tree(5, 1, true); tree(5, 4, true); tree(6, 2, true); tree(7, 1, false); tree(7, 3, false);
            hierarchy(new int[][] {{5, 4}, {5, 3}}, 1025, Set.of(0, 1, 31, 32, 33, 1023, 1024), true);
            hierarchy(new int[][] {{6, 3}, {5, 4}, {5, 3}}, 1026, Set.of(0, 32, 1023, 1024, 1025), true);
            hierarchy(new int[][] {{5, 4}, {5, 4}, {5, 4}, {5, 4}, {5, 4}, {5, 4}, {5, 4}, {5, 4}}, 33, Set.of(0, 32), true);
        } else if (quick) {
            for (int t = 5; t <= 16; t++) oneTime(t, t % 4 == 3 || t % 4 == 0);
            for (int t = 10; t <= 24; t++) table2(t);
        } else {
            for (int t = 5; t <= 16; t++) oneTime(t, t % 4 == 1 || t % 4 == 2);
            for (int f = 0; f < 3; f++) {
                for (int w = 0; w < 4; w++) tree(10 + 5 * f, 5 + 4 * f + w, true);
                tree(11 + 5 * f, 6 + 4 * f, true); tree(12 + 5 * f, 7 + 4 * f, false);
                hierarchy(new int[][] {{10 + 5 * f, 7 + 4 * f}, {10 + 5 * f, 8 + 4 * f}}, 33, Set.of(0, 32), false);
            }
            tree(5, 7, true); tree(10, 3, true); tree(15, 3, true);
            hierarchy(new int[][] {{5, 3}, {15, 11}}, 33, Set.of(0, 32), false);
            hierarchy(new int[][] {{20, 15}, {10, 7}}, 33, Set.of(0, 32), false);
        }
    }
    static void table2(int t) {
        var s = LMSigParameters.getParametersForType(t);
        System.out.println("Table2 " + t + " => " + s.getM() + " " + s.getH() + " " + block(t > 14));
    }
}
