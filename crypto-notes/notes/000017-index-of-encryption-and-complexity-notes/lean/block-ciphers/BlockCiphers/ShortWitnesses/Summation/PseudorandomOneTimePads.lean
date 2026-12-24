import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation
import Foundations.Math.Sizes
import Foundations.Prob.Padding
import Foundations.Prob.Tree

/-! A length-doubling generator gives pseudorandom one-time pads for every space of strings of bounded length, each
bit being read from a leaf of the generator's tree (`Sec.of_doubling`). Any sufficiently long string can serve as
the key of such a pad (`Sec.pads_of_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

variable {lam s M t : ℕ} {ε : ℝ}

theorem Sec.nonneg (sec : Sec lam s ε M t) : 0 ≤ ε := le_trans (by positivity) sec.small

theorem Sec.one_div_le (sec : Sec lam s ε M t) : 1 / 2 ^ lam ≤ ε :=
  le_trans (by gcongr; exact_mod_cast one_le_two.trans sec.two_le) sec.small

/-- A common bound on the key length and on the size of a field. -/
theorem Sec.le_mul_two_pow (sec : Sec lam s ε M t) {h : ℕ} (pos : 1 ≤ h) :
    lam < lam * 2 ^ h ∧ 2 ^ h ≤ lam * 2 ^ h ∧ 4 ≤ lam * 2 ^ h :=
  have two := sec.two_le
  have field : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  ⟨(Nat.lt_mul_iff_one_lt_right (by omega)).2 field, Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul two field⟩

/-- A string with at least lam bits serves as a key by reading lam of its bits. -/
theorem Sec.pads_of_le (sec : Sec lam s ε M t) {E : Str} (hE : lam ≤ len E) (A : Str) (hA : len A ≤ M) :
    ∃ pad : E → A, Pseudorandom s ε pad ∧ LocalCirc pad t := by
  obtain ⟨pad, hpad, ht⟩ := sec.pads A hA
  obtain ⟨ι⟩ : Nonempty (Fin lam ↪ Idx E) := Function.Embedding.nonempty_of_card_le (by simpa [card_idx] using hE)
  exact ⟨fun y => pad fun l => bit (ι l) y,
    hpad.comp_key ((law_comp (law_bijective (bitsEquiv E).bijective) fun v l => v (ι l)).trans
      (law_restrict ι.injective)), ht.comp_proj (by fun_prop)⟩

/-- Bit j of a pad is taken to be the first bit of the leaf at the address of j. -/
theorem Sec.of_doubling {s₀ c d : ℕ} {G : Key lam → F2 → Key lam} (hG : Pseudorandom s₀ ε G) (hc : HasCirc G c)
    (ht : d * c ≤ t) (hs : s + (2 * s + 1) * t ≤ s₀) (h2 : 2 ≤ lam) (h1 : 1 ≤ t)
    (small : (lam : ℝ) / 2 ^ lam ≤ d * 2 ^ d * ε) : Sec lam s (d * 2 ^ d * ε) (2 ^ d) t := by
  refine ⟨fun A hA => ?_, small, h2, h1⟩
  obtain ⟨ad, inj⟩ := exists_code (Idx A) hA
  let first : Fin lam := ⟨0, by omega⟩
  refine ⟨fun k => ofBits A id fun j => treeLeaf G k (List.ofFn (ad j)) first, ?_,
    (isProj_ofBits id).comp_local (.pi fun j => ?_)⟩
  · have bits := (hG.leaves hc (le_trans (by gcongr) hs) inj).uncurry.restrict (Prod.mk_left_injective first)
    refine (bits.map_proj (isProj_ofBits id) (law_ofBits Function.injective_id)).mono le_rfl ?_
    have := hG.nonneg
    rw [card_idx]
    gcongr
    exact_mod_cast hA
  · exact ((IsProj.apply first).comp_circ ((hasCirc_treeLeaf hc _).mono (by rwa [List.length_ofFn]))).localCirc

section size
variable {c C Z : ℕ} (hZ : 2 ≤ Z) (hC : 3 * c + 6 ≤ C)
include hZ hC

/-- The choice of the depth of the tree that gives the pads. -/
theorem exists_depth {l : ℕ} (hl : 1 ≤ l) (h : Z ^ C ≤ 2 ^ (l + 1)) :
    ∃ e, e ≤ 2 * l ∧ Z ^ (c + 2) ≤ 2 ^ e ∧ Z ^ c * (e * 2 ^ e) ≤ Z ^ C := by
  refine ⟨Nat.clog 2 (Z ^ (c + 2)), Nat.clog_le_of_le_pow ?_, Nat.le_pow_clog one_lt_two _, ?_⟩
  · exact ((Nat.pow_le_pow_right (by omega) (by omega)).trans h).trans (Nat.pow_le_pow_right two_pos (by omega))
  · have pos : 1 < Z ^ (c + 2) := Nat.one_lt_pow (by omega) hZ
    have pred := Nat.pow_pred_clog_lt_self one_lt_two pos
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos one_lt_two pos).ne'
    rw [he] at pred ⊢
    have len : 2 ^ (e + 1) ≤ Z ^ (c + 2 + 1) := le_pow_add 1 hZ (by simp only [Nat.pred_succ] at pred; omega)
    exact (mul_le_pow_add le_rfl (mul_le_pow_add (Nat.lt_two_pow_self.le.trans len) len)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- The size of the tests and of the tree stays within the security of the generator. -/
theorem add_mul_le_pow {t : ℕ} (ht : t ≤ Z) : Z ^ (c + 3) + (2 * Z ^ (c + 3) + 1) * t ≤ Z ^ C := by
  have : 1 ≤ Z ^ (c + 3) := Nat.one_le_pow _ _ (by omega)
  refine (le_pow_add (l := c + 3 + 1) 2 hZ ?_).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ Z (c + 3)]
  nlinarith [Nat.mul_le_mul_left (Z ^ (c + 3)) ht, Nat.mul_le_mul_left (Z ^ (c + 3)) hZ,
    Nat.mul_le_mul_right Z this]

end size

end Pke.Kdm
