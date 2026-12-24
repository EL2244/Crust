import Theorems.BinaryField.Polynomials
import Theorems.Curve.BinaryCount
import Theorems.Domain
import Theorems.Sp800186.BinaryPrimes

/-! 3.3, C.1 and C.2.4: the curves over binary fields. -/
namespace Standards.Sp800186

/-- `T` is a point of the quadratic twist. -/
theorem valid_of_binary_twist {m r odd} [Fact (Irreducible (modulus r))] (D : Domain (.binary m r odd)) (hn : D.n.Prime)
    (T : GF2 m r × GF2 m r)
    (h : Spaced.Fits r ∧ D.b ≠ 0 ∧ 2 < D.n ∧ D.OnCurve (some D.G) ∧ Curve.OnCurve ⟨D.a + 1, D.b⟩ (K := .binary m r odd) (some T) ∧
      D.binaryWeierstrass.isMul (D.n - 1) D.G (BinaryWeierstrass.neg (some D.G)) ∧
      ∀ c ≤ (2 * 2 ^ m + 1) / D.n, c = 0 ∨ c = D.h ∨
        BinaryWeierstrass.isMul ⟨D.a + 1, D.b⟩ (2 * 2 ^ m + 2 - c * D.n) T none) : D.Valid :=
  have : D.toCurve.Smooth := ⟨h.2.1⟩
  have := Curve.Smooth.binaryWeierstrass D.toCurve
  have := BinaryWeierstrass.order_and_card h.1 odd hn h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  ⟨h.2.2.2.1, hn, h.2.2.1, this.1, this.2⟩

instance K163.valid : K163.Valid := valid_of_binary_twist _ K163.prime
  (0x2#163, 0x55cd6c9e02ea3c7ea31947cd5155e04fcde5f90af#163)
  (by decide +kernel)
instance K233.valid : K233.Valid := valid_of_binary_twist _ K233.prime
  (0x6#233, 0x1f51ead82f8b6c4b7defad4ec05c9a6bb25654a6f6c4214f2667dd5f65a#233)
  (by decide +kernel)
instance K283.valid : K283.Valid := valid_of_binary_twist _ K283.prime
  (0x6#283, 0x54ad4d55e7387c2863d8e214f2f3fd19a708d201ebf31ba00fab9fafc4c294e1ea76572#283)
  (by decide +kernel)
instance K409.valid : K409.Valid := valid_of_binary_twist _ K409.prime
  (0x3#409, 0x1757486742c09f6b73d2bf0e09946d2ba8d547ed26a431accd3538b35db4e1d61d31488bbf555d882ab73d95c8b9f69b614c781#409)
  (by decide +kernel)
instance K571.valid : K571.Valid := valid_of_binary_twist _ K571.prime
  (0x3#571, 0x66a8a76d332c0ef206cfaa2e6061ed1892c8b812b576866b4b9c4e958213ca7a9ba71068a34b14fe1631df852fea91d38765389efc01ff979cdfd0513dcd52a0a14ff0b5059ebaf#571)
  (by decide +kernel)
instance B163.valid : B163.Valid := valid_of_binary_twist _ B163.prime
  (0x4#163, 0x7c9998bc871efcbe1fadfcd9d5a0248abb6aa5407#163)
  (by decide +kernel)
instance B233.valid : B233.Valid := valid_of_binary_twist _ B233.prime
  (0x3#233, 0x121ff3ddd9949100c99c485fa993952b44b8682a12e74c0a1267834201a#233)
  (by decide +kernel)
instance B283.valid : B283.Valid := valid_of_binary_twist _ B283.prime
  (0x2#283, 0x57d89fa3fafdd89c3f163c1d90dc62d189d300d3a46148dc623510ede287942c043619b#283)
  (by decide +kernel)
instance B409.valid : B409.Valid := valid_of_binary_twist _ B409.prime
  (0x3#409, 0xcb41f9b8301af764f405e044ff47a0de9486e65bc47bda35c5f3c3b436dd9fce4fca42189b10dc2248300da78ea03639a9586a#409)
  (by decide +kernel)
instance B571.valid : B571.Valid := valid_of_binary_twist _ B571.prime
  (0x2#571, 0x4171b7631c9e461ab4d51e519775ae3bf3636e0c0225a7acda62eabf5969c0e838b48704ea7fa883cf3bbad6b6ca471cd1e4b73ff998b39c48c40717de2ef5364600eb007ee2d28#571)
  (by decide +kernel)

end Standards.Sp800186
