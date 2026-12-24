import Authority.AuthorityProofs.Via
import Validator.ValidatorProofs.SetUpTest
namespace ByteValidator
theorem plain (c x r g bs) (n : theN.run c x r g bs ≠ none) : ∃ a ∈ g (gpt 3 3 32 0 (role "hm") (zf 32 c.pid)), theN.hm x = a.out 144 0 := by
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨_, _, k, y, -⟩ := run_in e
  obtain ⟨-, -, ⟨-, p, a, u, v, w⟩, -⟩ := check_ok k (i := 0) rfl
  obtain ⟨-, _, _, t, -⟩ := run_ok y
  obtain ⟨⟨_, -, o, -⟩, -⟩ := ledgerV_ok _ _ _ _ _ _ t
  have l := zf_len (o.1.trans_le (by decide : 31 ≤ 32))
  rw [gb, l] at u
  cases u
  exact ⟨a, by rwa [List.take_of_length_le l.le] at v, w.symm⟩
end ByteValidator
#print axioms ByteValidator.plain
