import Standards.Rfc8554Second.Agree
import Standards.Rfc9858
import Standards.Rfc9858Second

/-! The two texts of RFC 9858 define the same hash functions and tables. The first text gives SHAKE256 the limit of
SHA-256, which is the least `max` of the second. -/
namespace Standards.Rfc9858Second.Agree
open Rfc8554Second.Agree (ots lms)

theorem SHA256_192 : SHA256_192.bytes = Rfc9858.SHA256_192 := rfl
theorem SHAKE256_256 (max h) [Limit max] : SHAKE256_256.bytes max = Rfc9858.SHAKE256_256 max h := rfl
theorem SHAKE256_192 (max h) [Limit max] : SHAKE256_192.bytes max = Rfc9858.SHAKE256_192 max h := rfl
theorem Table1 : Table1 (2 ^ 61) = Rfc9858.Table1.map ots := rfl
theorem Table2 : Table2 (2 ^ 61) = Rfc9858.Table2.map lms := rfl
theorem lmotsTable : lmotsTable (2 ^ 61) = Rfc9858.table1.map ots := rfl
theorem lmsTable : lmsTable (2 ^ 61) = Rfc9858.table2.map lms := rfl

theorem verify (pub message S h) :
    verify (2 ^ 61) pub message S = Rfc8554.HSS.verify Rfc9858.table1 Rfc9858.table2 pub S message h := by
  rw [Rfc9858Second.verify, lmotsTable, lmsTable, Rfc8554Second.Agree.HSS.verify]

end Standards.Rfc9858Second.Agree
