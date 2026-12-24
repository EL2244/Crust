// Usage: compiled for make.py, which runs it (Bouncy Castle 1.87, JDK 21)
import java.io.*;
import org.bouncycastle.asn1.ASN1ObjectIdentifier;
import org.bouncycastle.asn1.nist.NISTObjectIdentifiers;
import org.bouncycastle.crypto.Signer;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.*;
import org.bouncycastle.util.encoders.Hex;

/** Answers "identifier family h d signature message key" with the verdict of Bouncy Castle: b1, b0, or fail if the
 *  input is refused. d = 0 stands for XMSS. The identifier chooses the parameter set unless it is 0. */
public class Verify {
  static byte[] b(String s) { return Hex.decode(s.substring(1)); }

  public static void main(String[] args) throws IOException {
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    for (String line; (line = in.readLine()) != null; ) {
      String[] a = line.split(" ");
      int oid = Integer.parseInt(a[0]), k = Integer.parseInt(a[1]), h = Integer.parseInt(a[2]), d = Integer.parseInt(a[3]);
      ASN1ObjectIdentifier digest = k == 1 ? NISTObjectIdentifiers.id_sha256 : NISTObjectIdentifiers.id_shake256_len;
      try {
        Signer signer = d == 0 ? new XMSSSigner() : new XMSSMTSigner();
        signer.init(false, d == 0
            ? new XMSSPublicKeyParameters.Builder(oid > 0 ? XMSSParameters.lookupByOID(oid)
                : new XMSSParameters(h, digest, 32)).withPublicKey(b(a[6])).build()
            : new XMSSMTPublicKeyParameters.Builder(oid > 0 ? XMSSMTParameters.lookupByOID(oid)
                : new XMSSMTParameters(h, d, digest, 32)).withPublicKey(b(a[6])).build());
        signer.update(b(a[5]), 0, b(a[5]).length);
        System.out.println(signer.verifySignature(b(a[4])) ? "b1" : "b0");
      } catch (RuntimeException e) { System.out.println("fail"); }
    }
  }
}
