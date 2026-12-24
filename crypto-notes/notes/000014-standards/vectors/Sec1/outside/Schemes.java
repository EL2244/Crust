// Usage: java -cp bcprov-jdk18on-1.87.jar Schemes.java > ../bouncycastle.vec (Bouncy Castle 1.87, JDK 21)
// Writes vectors for ECIES and MQV on pseudorandom inputs by Bouncy Castle. With static keys its IESEngine leaves R
// out of the key derivation, and with XOR it takes MK first, as 5.1.3 does outside the mode for version 1.0.
import java.math.BigInteger;
import java.util.*;
import org.bouncycastle.asn1.nist.NISTNamedCurves;
import org.bouncycastle.crypto.*;
import org.bouncycastle.crypto.agreement.*;
import org.bouncycastle.crypto.digests.*;
import org.bouncycastle.crypto.engines.*;
import org.bouncycastle.crypto.generators.KDF2BytesGenerator;
import org.bouncycastle.crypto.macs.*;
import org.bouncycastle.crypto.modes.*;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.math.ec.ECPoint;
import org.bouncycastle.util.BigIntegers;

class Schemes {
    static Random rng = new Random(1);
    static byte[] bytes(int n) { byte[] b = new byte[n]; rng.nextBytes(b); return b; }
    static String h(byte[] b) { return HexFormat.of().formatHex(b); }
    static String point(ECPoint P) { return P.getAffineXCoord().toBigInteger() + " " + P.getAffineYCoord().toBigInteger(); }

    public static void main(String[] args) throws Exception {
        for (String name : new String[] {"P-192", "P-256", "K-163", "B-163", "K-233"}) {
            ECDomainParameters T = new ECDomainParameters(NISTNamedCurves.getByName(name));
            BigInteger[] d = new BigInteger[4];
            ECPrivateKeyParameters[] priv = new ECPrivateKeyParameters[4];
            ECPublicKeyParameters[] pub = new ECPublicKeyParameters[4];
            for (int i = 0; i < 4; i++) {
                d[i] = new BigInteger(T.getN().bitLength() - 1, rng);
                priv[i] = new ECPrivateKeyParameters(d[i], T);
                pub[i] = new ECPublicKeyParameters(T.getG().multiply(d[i]).normalize(), T);
            }
            ECMQVBasicAgreement mqv = new ECMQVBasicAgreement();
            mqv.init(new MQVPrivateParameters(priv[0], priv[1], pub[1]));
            byte[] z = BigIntegers.asUnsignedByteArray(mqv.getFieldSize(), mqv.calculateAgreement(new MQVPublicParameters(pub[2], pub[3])));
            System.out.printf("mqv-%s %s %s %s %s => x%s%n", name, d[0], d[1], point(pub[2].getQ()), point(pub[3].getQ()), h(z));
            for (int enc : new int[] {0, 1, 3, 5}) {
                int cofactor = T.getH().equals(BigInteger.ONE) ? enc & 1 : 1, compress = rng.nextInt(2);
                BasicAgreement dh = cofactor == 1 ? new ECDHCBasicAgreement() : new ECDHBasicAgreement();
                byte[] M = bytes(32), info1 = bytes(3), info2 = bytes(4);
                DerivationFunction kdf = new KDF2BytesGenerator(new SHA256Digest());
                Mac mac = new HMac(new SHA1Digest());
                IESEngine ies;
                CipherParameters p;
                if (enc == 0) {
                    ies = new IESEngine(dh, kdf, mac);
                    p = new IESParameters(info1, info2, 160);
                } else {
                    BlockCipher aes = AESEngine.newInstance();
                    ies = new IESEngine(dh, kdf, mac, new DefaultBufferedBlockCipher(
                        enc < 4 ? CBCBlockCipher.newInstance(aes) : SICBlockCipher.newInstance(aes)));
                    p = new ParametersWithIV(new IESWithCipherParameters(info1, info2, 160, 128 + 64 * ((enc - 1) % 3)), new byte[16]);
                }
                ies.init(true, priv[0], pub[1], p);
                String C = h(pub[0].getQ().getEncoded(compress == 1)) + h(ies.processBlock(M, 0, M.length));
                String S = String.format("%s 2 0 %d %d %d 0", name, enc, cofactor, compress);
                System.out.printf("ecies-encrypt-%s %s x%s x%s x%s %s => x%s%n", S, point(pub[1].getQ()), h(M), h(info1), h(info2), d[0], C);
                System.out.printf("ecies-decrypt-%s %s x%s x%s x%s => x%s%n", S, d[1], C, h(info1), h(info2), h(M));
            }
        }
    }
}
