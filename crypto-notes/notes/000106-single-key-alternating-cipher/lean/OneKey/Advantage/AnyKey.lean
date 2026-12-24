import OneKey.Advantage.UniformKey
import OneKey.Game.KeyLists

/-!
# Any distribution of the key

We draw `1 / δ` candidates for the key and show the list to the distinguisher. That recreates the case of a uniform key, with
`1 / δ` keys in place of `N`.
-/

namespace OneKey
open Equiv Finset

variable {K X : Type} {r n qe qp : ℕ} {key : Law K} {φ : K → Fin (r + 1) → Perm X} {δ ε x : ℝ}

/-- Each of the keyed permutations sends a given input to a given output with probability at most `δ`. -/
def AlmostUniform (key : Law K) (φ : K → Fin (r + 1) → Perm X) (δ : ℝ) : Prop :=
  ∀ i v u, (key.pr fun k => φ k i v = u) ≤ δ

variable [Fintype X]

theorem AlmostUniform.one_le (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) : 1 ≤ 2 ^ n * δ := by
  obtain ⟨v⟩ := (Fintype.card_pos_iff (α := X)).1 (hX ▸ Nat.two_pow_pos n)
  calc _ = ∑ u, key.pr fun k => φ k 0 v = u := (key.map fun k => φ k 0 v).sum_pr.symm
    _ ≤ ∑ _u : X, δ := sum_le_sum fun u _ => h 0 v u
    _ = _ := by simp [hX]

theorem AlmostUniform.pos (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) : 0 < δ :=
  pos_of_mul_pos_right (one_pos.trans_le (h.one_le hX)) (by positivity)

/-- A union bound over all links, with probability `1 / n!` for each, is negligible. -/
theorem AlmostUniform.negligible (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) (large : 32 ≤ n) {c : ℕ}
    (hc : c ≤ n * (2 ^ n * 2 ^ n)) : c / (n.factorial : ℝ) ≤ δ := by
  have : c * 2 ^ n ≤ n.factorial :=
    calc _ ≤ n * (2 ^ n * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ hc
      _ = n * (2 ^ n) ^ 3 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (by nlinarith)).trans (factorial_large large)
  have cast : (c * 2 ^ n : ℝ) ≤ n.factorial := by exact_mod_cast this
  rw [div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos)]
  linarith [mul_le_mul_of_nonneg_left cast (h.pos hX).le, mul_le_mul_of_nonneg_left (h.one_le hX) c.cast_nonneg]

/-- If the bound says anything, then the blocks are long and `δ` is small. -/
theorem AlmostUniform.large (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (small : loss r n ^ r * δ ≤ 1) : (32 ≤ n ∧ r + 1 ≤ n) ∧ δ ≤ 1 / 5 := by
  have pos := h.pos hX
  have hW := le_loss hr hn
  have := mul_le_mul_of_nonneg_right (hW.trans (le_self_pow₀ (by linarith) (by omega : r ≠ 0))) pos.le
  exact ⟨large_of_loss_pow_le hr hn (le_of_mul_le_mul_right (small.trans (h.one_le hX)) pos), by linarith⟩

variable [DecidableEq X]

/-- It is enough to treat a uniform key from a list of about `1 / δ` keys, of which at most `n` agree on any one link. -/
theorem AlmostUniform.Adv_le_of_lists (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (small : loss r n ^ r * δ ≤ 1) (hε : 0 ≤ ε)
    (lists : ∀ (m : ℕ) [NeZero m], m ≤ 2 ^ n → (m : ℝ)⁻¹ ≤ 5 / 4 * δ → ∀ ψ : Fin m → Fin (r + 1) → Perm X,
      (∀ i, Multiplicity (ψ · i) n) → Adv (unif (Fin m)) (fun j => sequential (ψ j)) qe qp ≤ ε) :
    Adv key (fun k => sequential (φ k)) qe qp ≤ ε + δ := by
  obtain ⟨⟨long, rounds⟩, fifth⟩ := h.large hX hr hn small
  have pos := h.pos hX
  obtain ⟨m, below, above⟩ : ∃ m : ℕ, m * δ ≤ 1 ∧ 1 < (m + 1) * δ :=
    ⟨⌊1 / δ⌋₊, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩
  have : NeZero m := ⟨by rintro rfl; push_cast at above; linarith⟩
  have few : m ≤ 2 ^ n := by exact_mod_cast le_of_mul_le_mul_right (below.trans (h.one_le hX)) pos
  have enough : (m : ℝ)⁻¹ ≤ 5 / 4 * δ := by
    rw [← one_div, div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_neZero m))]
    linarith
  have bound : Adv key (fun k => sequential (φ k)) qe qp ≤ ε + Fintype.card (Fin (r + 1) × X × X) / n.factorial := by
    refine OneKey.Adv_le_of_lists (fun (t : Fin (r + 1) × X × X) k => φ k t.1 t.2.1 = t.2.2)
      (fun t => h t.1 t.2.1 t.2.2) below hε fun list ok => ?_
    refine lists m few enough (fun j => φ (list j)) fun i v u => ?_
    simpa only using ok (i, v, u)
  refine bound.trans (add_le_add le_rfl (h.negligible hX long ?_))
  simp only [Fintype.card_prod, Fintype.card_fin, hX]
  exact Nat.mul_le_mul_right _ rounds

/-- **Any key**, as long as the queries to the cipher do not far outnumber the others (Corollary 10.3). -/
theorem AlmostUniform.Adv_le_of_dominates (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n) (hr : 1 ≤ r)
    (hn : 1 ≤ n) (he : 1 ≤ qe) (hp : 1 ≤ qp) (hx : Dominates x r qe qp) :
    Adv key (fun k => sequential (φ k)) qe qp ≤ 16 * (r + 1) ^ 2 * (loss r n ^ r * x * δ) := by
  have pos := h.pos hX
  have hW : 1 ≤ loss r n ^ r := one_le_pow₀ (le_trans (by norm_num) (le_loss hr hn))
  have one : 1 ≤ x := (Nat.one_le_cast.2 hp).trans hx.rounds
  have first : δ ≤ loss r n ^ r * δ := le_mul_of_one_le_left pos.le hW
  have second : loss r n ^ r * δ ≤ (r + 1) ^ 2 * x * (loss r n ^ r * δ) :=
    le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) one)
  refine Adv_le_of_lt_one fun lt => (h.Adv_le_of_lists (ε := 12 * (r + 1) ^ 2 * loss r n ^ r * x * (5 / 4 * δ)) hX hr hn
    (by linarith) (by linarith) fun m _ few enough ψ hψ => ?_).trans (by linarith)
  refine (Adv_uniformKey_le hr hn hX (by simpa using few) hψ he hp hx).trans ?_
  rw [Fintype.card_fin, div_eq_mul_inv]
  have : 0 ≤ loss r n ^ r := by linarith
  gcongr

end OneKey
