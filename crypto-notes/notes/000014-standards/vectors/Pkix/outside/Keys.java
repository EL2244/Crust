// Usage, in vectors/: java -cp bcprov-jdk18on-1.87.jar Pkix/outside/Keys.java (Bouncy Castle 1.87, JDK 21)
// Writes the vectors of Bouncy Castle for RFC 8410, RFC 9881, RFC 9909 and RFC 9935. Each line of seeds.txt has an
// algorithm and the random octets that its key generation draws. The signatures are deterministic.
import java.nio.file.*;
import java.security.*;
import java.util.*;
import org.bouncycastle.asn1.*;
import org.bouncycastle.asn1.pkcs.PrivateKeyInfo;
import org.bouncycastle.asn1.x509.SubjectPublicKeyInfo;
import org.bouncycastle.crypto.CryptoServicesRegistrar;
import org.bouncycastle.jcajce.interfaces.*;
import org.bouncycastle.jce.provider.BouncyCastleProvider;
import org.bouncycastle.util.test.FixedSecureRandom;

class Keys {
    static Map<String, List<String>> files = new HashMap<>();
    static void out(String file, String... words) { files.computeIfAbsent(file, f -> new ArrayList<>()).add(String.join(" ", words)); }
    static String x(byte[] b) { return "x" + HexFormat.of().formatHex(b); }
    static String x(Key k) { return x(k.getEncoded()); }

    public static void main(String[] args) throws Exception {
        Security.addProvider(new BouncyCastleProvider());
        for (String line : Files.readAllLines(Path.of("Pkix/outside/seeds.txt"))) {
            String name = line.split(" ")[0];
            CryptoServicesRegistrar.setSecureRandom(new FixedSecureRandom(HexFormat.of().parseHex(line.split(" ")[1])));
            KeyPair pair = KeyPairGenerator.getInstance(name, "BC").generateKeyPair();
            String pub = x(pair.getPublic()), key = x(pair.getPrivate());
            var P = SubjectPublicKeyInfo.getInstance(pair.getPublic().getEncoded());
            var K = PrivateKeyInfo.getInstance(pair.getPrivate().getEncoded());
            String id = x(P.getAlgorithm().getAlgorithm().getEncoded()), bits = x(P.getPublicKeyData().getOctets());

            // A SIGNED structure over a sequence of the length of the name and the name
            var tbs = new DERSequence(new ASN1Encodable[] {new ASN1Integer(name.length()), new DERUTF8String(name)});
            byte[] signed = null;
            if (name.matches("Ed.*|.*DSA.*")) {
                Signature s = Signature.getInstance(name, "BC");
                s.initSign(pair.getPrivate());
                s.update(tbs.getEncoded());
                signed = new DERSequence(new ASN1Encodable[] {tbs, P.getAlgorithm(), new DERBitString(s.sign())}).getEncoded();
            }
            String M = x(tbs.getEncoded());

            if (pair.getPrivate() instanceof MLKEMPrivateKey k) {
                for (Key form : List.of(k, k.getPrivateKey(true), k.getPrivateKey(false)))
                    out("Rfc9935/bouncycastle/keys.vec", "key-pair", x(form), "=>", pub);
            } else if (pair.getPrivate() instanceof MLDSAPrivateKey k) {
                boolean first = name.endsWith("44");
                String file = "Rfc9881/bouncycastle/keys.vec";
                out(first ? "Rfc9881/bouncycastle.vec" : file, "sign", x(k.getPrivateKey(true)), M, x(new byte[32]), "=>", x(signed));
                out(file, "verify", pub, x(signed), "=> 1");
                for (Key form : first ? List.of(k, k.getPrivateKey(true), k.getPrivateKey(false)) : List.of(k))
                    out(file, "key-pair", x(form), "=> 1", pub);
            } else {
                boolean slh = name.startsWith("SLH");
                String file = (slh ? "Rfc9909" : "Rfc8410") + "/bouncycastle.vec";
                out(file, "public", pub, "=>", id, bits, "1");
                out(file, "private", key, "=>", id, "" + K.getPrivateKey().getOctets().length, "0", K.hasPublicKey() ? bits : "0", "1");
                if (!slh) {
                    out(file, "key-pair", key, "=>", pub, "1");
                    if (signed == null) continue;
                    out(file, "sign", key, M, "=>", x(signed));
                    out(file, "verify", pub, x(signed), "=> 1 1");
                    continue;
                }
                // Nine of the short signatures are kept, and all enter by their digests.
                if (name.matches(".*-128S-WITH.*")) out(file, "verify", pub, x(signed), "=> 1");
                else if (name.matches(".*(SHA2-1..S|SHAKE-...S.*)")) out("Rfc9909/bouncycastle/verify.vec", "verify", pub, x(signed), "=> 1");
                out(name.contains("SHA2-128F") ? file : "Rfc9909/sign/bouncycastle.vec",
                    "sign", key, M, "0 =>", x(MessageDigest.getInstance("SHA-256").digest(signed)));
            }
        }
        for (var f : files.entrySet()) Files.write(Path.of(f.getKey()), f.getValue());
    }
}
