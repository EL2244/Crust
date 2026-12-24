// Usage: java -cp bcprov-jdk18on-1.87.jar Xmss.java sign|registry|judge > FILE.vec (Bouncy Castle 1.87, JDK 21)
// sign takes "f h d count…" as in README.md, where f numbers the function as the registry of WOTS+ does and d is 0
// for XMSS. large.vec is its output through grep -E 'verify|^[^ ]+ 1 '. judge reads "kind signature message key".
import java.io.*;
import java.security.SecureRandom;
import java.util.*;
import org.bouncycastle.crypto.*;
import org.bouncycastle.crypto.digests.*;
import org.bouncycastle.crypto.generators.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.*;

public class Xmss {
  static String x(byte[] b) { return "x" + HexFormat.of().formatHex(b); }
  static Digest digest(int f) {
    return new Digest[] {new SHA256Digest(), new SHA512Digest(), new SHAKEDigest(128), new SHAKEDigest(256)}[f - 1];
  }
  static String describe(String name, int n, int w, int len) {
    byte[] out = new byte[n];
    Digest d = digest(List.of("SHA-256", "SHA-512", "SHAKE128", "SHAKE256").indexOf(name) + 1);
    if (d instanceof Xof) ((Xof) d).doFinal(out, 0, n); else d.doFinal(out, 0);
    return x(out) + " " + n + " " + w + " " + len;
  }
  static byte[] sign(Signer s, byte[] m) throws Exception { s.update(m, 0, m.length); return s.generateSignature(); }

  static void sign(int f, int h, int d, int count, SecureRandom random) throws Exception {
    String suite = f + " " + (f % 2 == 1 ? 32 : 64) + " 16 " + h;
    Signer signer;
    String S, prf, root, seed;
    if (d == 0) {
      XMSSKeyPairGenerator g = new XMSSKeyPairGenerator();
      g.init(new XMSSKeyGenerationParameters(new XMSSParameters(h, digest(f)), random));
      XMSSPrivateKeyParameters k = (XMSSPrivateKeyParameters) g.generateKeyPair().getPrivate();
      S = x(k.getSecretKeySeed()); prf = x(k.getSecretKeyPRF()); root = x(k.getRoot()); seed = x(k.getPublicSeed());
      System.out.println("second.treeHash " + suite + " " + S + " " + seed + " 0 " + h + " " + x(new byte[32]) + " => " + root);
      (signer = new XMSSSigner()).init(true, k);
    } else {
      XMSSMTKeyPairGenerator g = new XMSSMTKeyPairGenerator();
      g.init(new XMSSMTKeyGenerationParameters(new XMSSMTParameters(h, d, digest(f)), random));
      XMSSMTPrivateKeyParameters k = (XMSSMTPrivateKeyParameters) g.generateKeyPair().getPrivate();
      S = x(k.getSecretKeySeed()); prf = x(k.getSecretKeyPRF()); root = x(k.getRoot()); seed = x(k.getPublicSeed());
      (signer = new XMSSMTSigner()).init(true, k);
      suite += " " + d;
    }
    // Only the last of count signatures is written.
    for (int i = 0; i < count; i++) {
      byte[] m = new byte[random.nextInt(70)];
      random.nextBytes(m);
      String sig = x(sign(signer, m)), kind = d == 0 ? "second.XMSS" : "second.XMSSMT";
      if (i < count - 1) continue;
      System.out.println(String.join(" ", kind + "_sign", suite, x(m), "" + i, S, prf, root, seed, "=>", "" + count, sig));
      System.out.println(String.join(" ", kind + "_verify", suite, sig, x(m), "x00000000" + root.substring(1) + seed.substring(1), "=> 1"));
    }
  }

  static boolean judge(String kind, byte[] sig, byte[] m, byte[] pk) {
    int oid = java.nio.ByteBuffer.wrap(pk).getInt();
    Signer s = kind.equals("XMSS") ? new XMSSSigner() : new XMSSMTSigner();
    s.init(false, kind.equals("XMSS")
      ? new XMSSPublicKeyParameters.Builder(XMSSParameters.lookupByOID(oid)).withPublicKey(pk).build()
      : new XMSSMTPublicKeyParameters.Builder(XMSSMTParameters.lookupByOID(oid)).withPublicKey(pk).build());
    s.update(m, 0, m.length);
    return s.verifySignature(sig);
  }

  public static void main(String[] a) throws Exception {
    SecureRandom random = SecureRandom.getInstance("SHA1PRNG");
    random.setSeed(8391);
    if (a[0].equals("sign"))
      for (int i = 1; i < a.length; i += 4)
        sign(Integer.parseInt(a[i]), Integer.parseInt(a[i + 1]), Integer.parseInt(a[i + 2]), Integer.parseInt(a[i + 3]), random);
    if (a[0].equals("registry")) {
      for (int i = 1; i <= 12; i++) {
        XMSSParameters p = XMSSParameters.lookupByOID(i);
        System.out.println("second.XMSS.registry " + i + " => " + describe(p.getTreeDigest(), p.getTreeDigestSize(),
          p.getWinternitzParameter(), p.getLen()) + " " + p.getHeight());
      }
      for (int i = 1; i <= 32; i++) {
        XMSSMTParameters p = XMSSMTParameters.lookupByOID(i);
        System.out.println("second.XMSSMT.registry " + i + " => " + describe(p.getTreeDigest(), p.getTreeDigestSize(),
          p.getWinternitzParameter(), p.getLen()) + " " + p.getHeight() + " " + p.getLayers());
      }
    }
    if (a[0].equals("judge"))
      for (String line : new BufferedReader(new InputStreamReader(System.in)).lines().toList()) {
        String[] v = line.split(" ");
        byte[] sig = HexFormat.of().parseHex(v[1]), m = HexFormat.of().parseHex(v[2].replace("-", "")), pk = HexFormat.of().parseHex(v[3]);
        System.out.println(String.join(" ", "second." + v[0] + ".verify", x(sig), x(m), x(pk), "=>", judge(v[0], sig, m, pk) ? "1" : "0"));
      }
  }
}
