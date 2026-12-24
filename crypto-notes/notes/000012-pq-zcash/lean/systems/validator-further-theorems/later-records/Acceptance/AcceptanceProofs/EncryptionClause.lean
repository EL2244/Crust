import Acceptance.ShortWitness
import Acceptance.AcceptanceProofs.RowClauses
import Validator.ValidatorProofs.SetUpTest
import Authority.AuthorityProofs.SealItem
namespace ByteValidator
attribute [local irreducible] Tables.census Tables.censusFacts Tables.censusWide Tables.ok in
theorem cen_on {c r s} {fl : Files Lib} (h : theM.ok c fl r) (l : s ≤ fl.x.two.toNat) : let T := (fl.at s).tb; T.ok ∧ T.census ∧ T.censusFacts fl.x.ap.hm ∧ T.censusWide := by
  have t := (ok_on h).2 s l
  simp only [Files.tests, Files.fixed, Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, -⟩, -⟩, -⟩, -⟩, t2⟩, -⟩, -⟩, -⟩ := t
  exact ⟨t0, t1, (by unfold Files.on; split <;> rfl : (fl.on s).x.ap.hm = fl.x.ap.hm) ▸ t2, ((ok_armed h).2 s l).2⟩
theorem rows_encrypt : RowsEncrypt := fun c fl r g bs n b _ i l => by
  obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨D, _, ck, n, -⟩ := run_in (f := Raws.of fl) n
  rw [Raws.load, List.getD_eq_getElem?_getD, List.getElem?_map] at l
  rcases e : ((Raws.of fl).b0 :: (Raws.of fl).bs)[b]? with _ | y <;> rw [e] at l
  · cases l
  obtain ⟨⟨c1, c2, -⟩, -⟩ := check_ok ck e
  have := c1.1.2.1
  simp only [Option.map_some, Option.getD_some, Br0.steps, List.length_map, List.length_zipIdx] at l
  obtain ⟨t0, t1, t2, t3⟩ := cen_on (s := i) (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (run_ok n).1).2 _
    (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e))) (by
    rw [Br0.files, Kit0.files, (lib_eq _).2]
    by_cases h : y.k.ns = 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega)
  rw [show y.files.x.ap.hm = theN.hm fl from (lib_eq _).1.trans (hm_eq ck e), ← kit_eq e] at t2
  rw [← kit_eq e] at t0 t1 t3
  exact ⟨Tables.ok_of _ t0, fun x po v a p k _ u => rows_force _ t1 t2 t3 a p k u⟩
end ByteValidator
#print axioms ByteValidator.rows_encrypt
