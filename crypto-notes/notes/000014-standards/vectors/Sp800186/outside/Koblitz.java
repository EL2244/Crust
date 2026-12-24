// Usage: java -cp bcprov-jdk18on-1.87.jar Koblitz.java > ../bouncycastle.vec (Bouncy Castle 1.87, JDK 21)
// Writes vectors for steps 1 to 8 of G.2, and for its result, on pseudorandom inputs by Bouncy Castle.
import java.lang.reflect.*;
import java.math.BigInteger;
import java.util.Random;
import org.bouncycastle.asn1.nist.NISTNamedCurves;
import org.bouncycastle.asn1.x9.X9ECParameters;
import org.bouncycastle.math.ec.*;

class Koblitz {
    public static void main(String[] args) throws Exception {
        Random rng = new Random(186);
        Method reduce = Class.forName("org.bouncycastle.math.ec.Tnaf").getDeclaredMethod("partModReduction",
            ECCurve.AbstractF2m.class, BigInteger.class, byte.class, byte.class, byte.class);
        reduce.setAccessible(true);
        for (int m : new int[] {163, 233, 283, 409, 571}) {
            X9ECParameters T = NISTNamedCurves.getByName("K-" + m);
            byte a = T.getCurve().getA().toBigInteger().byteValue();
            for (int i = 0; i < 60; i++) {
                BigInteger k = new BigInteger(T.getN().bitLength() - 1, rng);
                byte C = (byte) (6 + rng.nextInt(10));
                Object r = reduce.invoke(null, T.getCurve(), k, a, (byte) (2 * a - 1), C);
                Field u = r.getClass().getField("u"), v = r.getClass().getField("v");
                u.setAccessible(true);
                v.setAccessible(true);
                System.out.printf("koblitz-reduce %d %d %d %s => %s %s%n", a, m, C, k, u.get(r), v.get(r));
                if (i == 0 && m < 283) {
                    ECPoint P = T.getG().normalize(), Q = P.multiply(k).normalize();
                    System.out.printf("koblitz-K-%d %d %s %s %s => %s %s%n", m, C, k, P.getAffineXCoord().toBigInteger(),
                        P.getAffineYCoord().toBigInteger(), Q.getAffineXCoord().toBigInteger(), Q.getAffineYCoord().toBigInteger());
                }
            }
        }
    }
}
