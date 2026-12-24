import ExceptionalChallengeCount
/-! Four parameter rows: certificate and bound / q. -/
namespace CorrAgreeCount
theorem row1 : Cert 196608 8191 40135 4845 23739 73756337 ∧ bound 196608 8191 40135 23739 73756337 * 2 ^ 133 ≤ 2 ^ 192 := by decide +kernel
theorem row2 : Cert 114688 511 7657 3453 51740 114505573 ∧ bound 114688 511 7657 51740 114505573 * 2 ^ 134 ≤ 2 ^ 192 := by decide +kernel
theorem row3 : Cert 417792 16383 82743 4857 24530 76416651 ∧ bound 417792 16383 82743 24530 76416651 * 2 ^ 260 ≤ 2 ^ 320 := by decide +kernel
theorem row4 : Cert 139264 1023 11938 4059 47366 123333865 ∧ bound 139264 1023 11938 47366 123333865 * 2 ^ 261 ≤ 2 ^ 320 := by decide +kernel
/-- negative control: one less in H is not a certificate -/
example : ¬ Cert 417792 16383 82743 4857 24530 76416650 := by decide +kernel
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
end CorrAgreeCount
