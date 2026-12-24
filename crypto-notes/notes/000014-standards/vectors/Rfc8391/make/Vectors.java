// Usage: compiled for make.py, which runs it (Bouncy Castle 1.87, JDK 21)
import java.io.*;
import java.security.SecureRandom;
import org.bouncycastle.crypto.*;
import org.bouncycastle.crypto.digests.*;
import org.bouncycastle.crypto.generators.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.*;
import org.bouncycastle.util.encoders.Hex;

/** Answers requests on standard input, one to a line, with Bouncy Castle. d = 0 stands for XMSS.
 *  "sign family h d count": makes a key and prints its parts and the signatures with indices below count.
 *  "verify family h d signature message key": prints b1, b0, or fail if the input is refused. */
public class Vectors {
  static String x(byte[] b) { return "x" + Hex.toHexString(b); }
  static byte[] b(String s) { return Hex.decode(s.substring(1)); }

  public static void main(String[] args) throws IOException, CryptoException {
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    SecureRandom random = new SecureRandom();
    for (String line; (line = in.readLine()) != null; ) {
      String[] a = line.split(" ");
      Digest digest = new Digest[] {new SHA256Digest(), new SHA512Digest(), new SHAKEDigest(128), new SHAKEDigest(256)}
          [Integer.parseInt(a[1]) - 1];
      int h = Integer.parseInt(a[2]), d = Integer.parseInt(a[3]);
      Signer signer = d == 0 ? new XMSSSigner() : new XMSSMTSigner();
      if (a[0].equals("verify")) {
        try {
          signer.init(false, d == 0
              ? new XMSSPublicKeyParameters.Builder(new XMSSParameters(h, digest)).withPublicKey(b(a[6])).build()
              : new XMSSMTPublicKeyParameters.Builder(new XMSSMTParameters(h, d, digest)).withPublicKey(b(a[6])).build());
          signer.update(b(a[5]), 0, b(a[5]).length);
          System.out.println(signer.verifySignature(b(a[4])) ? "b1" : "b0");
        } catch (RuntimeException e) { System.out.println("fail"); }
        continue;
      }
      AsymmetricCipherKeyPair pair;
      if (d == 0) {
        XMSSKeyPairGenerator g = new XMSSKeyPairGenerator();
        g.init(new XMSSKeyGenerationParameters(new XMSSParameters(h, digest), random));
        pair = g.generateKeyPair();
        XMSSPrivateKeyParameters k = (XMSSPrivateKeyParameters) pair.getPrivate();
        System.out.print(String.join(" ", x(k.getSecretKeySeed()), x(k.getSecretKeyPRF()), x(k.getRoot()),
            x(k.getPublicSeed()), x(((XMSSPublicKeyParameters) pair.getPublic()).getEncoded())));
      } else {
        XMSSMTKeyPairGenerator g = new XMSSMTKeyPairGenerator();
        g.init(new XMSSMTKeyGenerationParameters(new XMSSMTParameters(h, d, digest), random));
        pair = g.generateKeyPair();
        XMSSMTPrivateKeyParameters k = (XMSSMTPrivateKeyParameters) pair.getPrivate();
        System.out.print(String.join(" ", x(k.getSecretKeySeed()), x(k.getSecretKeyPRF()), x(k.getRoot()),
            x(k.getPublicSeed()), x(((XMSSMTPublicKeyParameters) pair.getPublic()).getEncoded())));
      }
      signer.init(true, pair.getPrivate());
      for (int i = 0; i < Integer.parseInt(a[4]); i++) {
        byte[] m = new byte[random.nextInt(100)];
        random.nextBytes(m);
        signer.update(m, 0, m.length);
        System.out.print(" " + x(m) + " " + x(signer.generateSignature()));
      }
      System.out.println();
    }
  }
}
