// Usage: java -cp bcprov-jdk18on-1.87.jar Agreement.java |
// awk '{print > (/^ffc/ ? "../bouncycastle-ffc.vec" : "../bouncycastle-ecc.vec")}' (Bouncy Castle 1.87, JDK 21)
// Writes the shared secrets of the FFC schemes with two primitives or with MQV, and of the ECC schemes on binary
// curves, by Bouncy Castle. The inputs come from java.util.Random.
import java.math.BigInteger;
import java.util.*;
import org.bouncycastle.asn1.nist.NISTNamedCurves;
import org.bouncycastle.crypto.agreement.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.math.ec.ECPoint;
import org.bouncycastle.util.BigIntegers;

class Agreement {
    static Random rng = new Random(1);
    static String x(byte[] b) { return " x" + HexFormat.of().formatHex(b); }
    static String x(BigInteger v) { return x(BigIntegers.asUnsignedByteArray(v)); }
    static String x(ECPoint P) { return x(P.getAffineXCoord().toBigInteger()) + x(P.getAffineYCoord().toBigInteger()); }
    static void line(String head, String keys, byte[] Z) {
        System.out.println(head + keys + " 0 " + 8 * Z.length + " 0 =>" + x(Z));
    }

    public static void main(String[] args) {
        DHParameters[] groups = {DHStandardGroups.rfc3526_2048, DHStandardGroups.rfc7919_ffdhe3072};
        for (int g = 0; g < 2; g++) {
            BigInteger p = groups[g].getP();
            DHParameters D = new DHParameters(p, groups[g].getG(), p.shiftRight(1));
            DHPrivateKeyParameters[] s = new DHPrivateKeyParameters[4];
            DHPublicKeyParameters[] P = new DHPublicKeyParameters[4];
            String[] pair = new String[4], pub = new String[4];
            for (int i = 0; i < 4; i++) {
                s[i] = new DHPrivateKeyParameters(new BigInteger(256, rng), D);
                P[i] = new DHPublicKeyParameters(D.getG().modPow(s[i].getX(), p), D);
                pub[i] = x(P[i].getY());
                pair[i] = x(s[i].getX()) + pub[i];
            }
            // U has the static pair 0 and the ephemeral pair 2, and V has 1 and 3.
            String at = " b " + 6 * g;
            int[][] forms = {{2, 3}, {2, 1}, {0, 3}};
            String[] keys = {" 1" + pair[0] + pub[1] + pair[2] + pub[3], pair[0] + pub[1] + pair[2], " 1" + pair[0] + pub[1] + pub[3]};
            for (int f = 0; f < 3; f++) {
                int e = forms[f][0], t = forms[f][1];
                MQVBasicAgreement mqv = new MQVBasicAgreement();
                mqv.init(new DHMQVPrivateParameters(s[0], s[e], P[e]));
                line(new String[] {"ffc-mqv2", "ffc-mqv1-U", "ffc-mqv1-V"}[f] + at, keys[f], BigIntegers.asUnsignedByteArray(
                    mqv.getFieldSize(), mqv.calculateAgreement(new DHMQVPublicParameters(P[1], P[t]))));
                DHUnifiedAgreement unified = new DHUnifiedAgreement();
                unified.init(new DHUPrivateParameters(s[0], s[e], P[e]));
                line(new String[] {"ffc-dhHybrid1", "ffc-dhHybridOneFlow-U", "ffc-dhHybridOneFlow-V"}[f] + at, keys[f],
                    unified.calculateAgreement(new DHUPublicParameters(P[1], P[t])));
            }
        }
        for (String name : new String[] {"K-233", "B-233", "B-283"}) {
            ECDomainParameters D = new ECDomainParameters(NISTNamedCurves.getByName(name));
            ECPrivateKeyParameters[] s = new ECPrivateKeyParameters[4];
            ECPublicKeyParameters[] P = new ECPublicKeyParameters[4];
            String[] pair = new String[4], pub = new String[4];
            for (int i = 0; i < 4; i++) {
                s[i] = new ECPrivateKeyParameters(new BigInteger(D.getN().bitLength() - 1, rng), D);
                P[i] = new ECPublicKeyParameters(D.getG().multiply(s[i].getD()).normalize(), D);
                pub[i] = x(P[i].getQ());
                pair[i] = x(s[i].getD()) + pub[i];
            }
            int[][] forms = {{2, 3}, {2, 1}, {0, 3}};
            String[] keys = {" 1" + pair[0] + pub[1] + pair[2] + pub[3], pair[0] + pub[1] + pair[2], " 1" + pair[0] + pub[1] + pub[3]};
            for (int f = 0; f < 3; f++) {
                int e = forms[f][0], t = forms[f][1];
                ECMQVBasicAgreement mqv = new ECMQVBasicAgreement();
                mqv.init(new MQVPrivateParameters(s[0], s[e], P[e]));
                line(new String[] {"fullMqv-", "onePassMqv-U-", "onePassMqv-V-"}[f] + name, keys[f], BigIntegers.asUnsignedByteArray(
                    mqv.getFieldSize(), mqv.calculateAgreement(new MQVPublicParameters(P[1], P[t]))));
                ECDHCUnifiedAgreement unified = new ECDHCUnifiedAgreement();
                unified.init(new ECDHUPrivateParameters(s[0], s[e], P[e]));
                line(new String[] {"fullUnified-", "onePassUnified-U-", "onePassUnified-V-"}[f] + name, keys[f],
                    unified.calculateAgreement(new ECDHUPublicParameters(P[1], P[t])));
            }
        }
    }
}
