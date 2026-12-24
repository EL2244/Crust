import Foundations.Prob.Shared
import Mod2Mod3.Scheme.Shallow

/-! # The matrix and the shallow function

Take a weak pseudorandom function that is a short sum of products. Independent keys down the side and random inputs across the
top give a lookup matrix. With one key, and with the pointers written as unit vectors, it is the function that (Shallow)
asks for. -/

namespace Mod2Mod3
open Pke Finset Pke.WeakPrfs.Lin

variable {Ω X : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Finite X] [Nonempty X] {F : Ω → X → F2} {K b N L : ℕ}

/-! ## Many keys -/

/-- The levels in the two reductions below, where each bit of the output has a circuit of size t. -/
private theorem size_le {t : ℕ} (N_pos : 0 < N) (small : t ≤ (2 ^ N) ^ 5) :
    2 ^ L + (2 * 2 ^ L + 1) * t ≤ 2 ^ (L + 8 * N) := by
  have two : 2 ≤ 2 ^ N := Nat.pow_le_pow_right two_pos N_pos
  have pos := Nat.two_pow_pos L
  rw [pow_add, pow_mul', mul_comm (2 ^ L)]
  generalize 2 ^ N = T at *
  generalize 2 ^ L = S at *
  monomial_bound two

/-- Each row is pseudorandom given the inputs, and is cheap to compute from them. So a hybrid argument replaces the rows one
after the other. -/
theorem SumOfProducts.lookupMatrix (h : SumOfProducts F K b) (random : PseudorandomValues F (L + 8 * N))
    (factors : K ≤ 2 ^ b) (short : b ≤ N) (N_pos : 0 < N) : LookupMatrix N K (b + b) L := by
  obtain ⟨Term, Pointer, _, _, table, pointer, terms, entries, cheap, form⟩ := h
  have value (k : Ω) : HasCirc (F k) ((2 ^ N) ^ 5) := by
    have two : 2 ≤ 2 ^ N := Nat.pow_le_pow_right two_pos N_pos
    have b_le := Nat.pow_le_pow_right two_pos short
    have terms := terms.trans b_le
    have factors := factors.trans b_le
    refine ((HasCirc.sum univ fun i _ => HasCirc.prod univ fun a _ => cheap i a fun π => table k (i, a, π)).congr
      (form k)).mono ?_
    simp only [card_univ, Fintype.card_fin, len_F2]
    generalize 2 ^ N = T at two b_le terms factors ⊢
    monomial_bound two
  have row := random (V N) (by simpa using Nat.pow_le_pow_right two_pos (show N ≤ L + 8 * N by omega))
  have rows := Pseudorandom.shared (ι := V N × V N) (P := fun (x : V N → X) k column => F k (x column)) row
    (fun k => .pi fun column => ((value k).comp_proj (IsProj.apply (δ := fun _ => X) column)).localCirc)
    (size_le N_pos le_rfl)
  refine ⟨(V N → X) × (V N × V N → Ω), Term, Pointer, inferInstance, inferInstance, ‹_›, ‹_›, fun ω row => table (ω.2 row),
    fun ω column => pointer (ω.1 column), terms.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right b b)),
    mul_le_pow_add factors entries, ?_⟩
  simp only [← form]
  refine (rows.map_proj IsProj.id.snd ((law_snd id).trans law_id)).mono le_rfl ?_
  have count : Fintype.card (V N × V N) * 2 ^ L ≤ 2 ^ (L + 8 * N) := by
    simpa [← pow_add] using Nat.pow_le_pow_right two_pos (show N + N + L ≤ L + 8 * N by omega)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast count

/-! ## One key -/

/-- The tables are the secret of Lemma 11.7, and the pointers are public. -/
theorem SumOfProducts.hasWeakPrf (h : SumOfProducts F K b) (random : PseudorandomValues F (L + 8 * N))
    (factors : K ≤ 2 ^ b) (short : b ≤ N) (b_pos : 0 < b) : HasWeakPrf N (b * 9) (Nat.clog 2 K + 4) L := by
  classical
  obtain ⟨Term, Pointer, _, _, table, pointer, terms, entries, cheap, form⟩ := h
  have values := random (V (4 * N + 3)) (by simpa using Nat.pow_le_pow_right two_pos (show 4 * N + 3 ≤ L + 8 * N by omega))
  have publish : LocalCirc (fun p : (V (4 * N + 3) → X) × (V (4 * N + 3) → F2) =>
      (fun α => unitVectors (pointer (p.1 α)), p.2)) (2 ^ b) :=
    .prodMk (.pi fun α => .pi fun t => ((cheap t.1 t.2.1 fun π => if t.2.2 = π then 1 else 0).comp_proj
      ((IsProj.apply (δ := fun _ => X) α).comp IsProj.id.fst)).localCirc) IsProj.id.snd.localCirc
  have published := Indist.map_local values publish
    (size_le (b_pos.trans_le short) (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))
  refine shallow_of_pairing (Ω := (V (4 * N + 3) → X) × Ω) (A := fun ω => table ω.2)
    (B := fun ω α => unitVectors (pointer (ω.1 α))) b_pos terms factors entries ?_
  rw [law_map, unif_map, ← law_fst (Ξ := Ω) (Ω := (V (4 * N + 3) → X) × (V (4 * N + 3) → F2))] at published
  simp only [pairing_unitVectors, ← form]
  rw [law_right_comm]
  exact published.mono le_rfl
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..)))

end Mod2Mod3
