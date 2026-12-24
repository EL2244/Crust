import RandomFrege.Simple.Growth
import RandomFrege.Stacks.Uniform
/-!
# Rare events, and quantities that are almost always polylogarithmic
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι : Type*}

/-- The events have probability at most `2⁻ᵗ`, up to a polylogarithmic factor. -/
def Rare (Φ : ι → SparseCNF κ) (t : ι → ℕ) (E : ∀ i, Point (Φ i).Var → Prop) : Prop :=
  ∃ w, Polylog Φ w ∧ ∀ i, Pr (E i) ≤ w i / 2 ^ t i

/-- The events have probability at most `1 / K`, up to a polylogarithmic factor. -/
abbrev Unlikely (Φ : ι → SparseCNF κ) (E : ∀ i, Point (Φ i).Var → Prop) : Prop := Rare Φ (fun i => (Φ i).k / 4) E

/-- `X` is polylogarithmic outside a negligible event, whose probability can be made smaller than any inverse
quasipolynomial. -/
def Few (Φ : ι → SparseCNF κ) (X : ∀ i, Point (Φ i).Var → ℕ) : Prop :=
  ∀ t, Polylog Φ t → ∃ w, Polylog Φ w ∧ Rare Φ t fun i x => w i < X i x

variable {Φ : ι → SparseCNF κ} {s t w : ι → ℕ} {A : ι → Type} [∀ i, Fintype (A i)]

namespace Rare
variable {E F : ∀ i, Point (Φ i).Var → Prop}

theorem mono (h : Rare Φ t E) (sub : ∀ i x, F i x → E i x) : Rare Φ t F :=
  let ⟨w, hw, bound⟩ := h
  ⟨w, hw, fun i => (Pr_mono (sub i)).trans (bound i)⟩

theorem weaken (h : Rare Φ t E) (le : ∀ i, s i ≤ t i) : Rare Φ s E :=
  let ⟨w, hw, bound⟩ := h
  ⟨w, hw, fun i => (bound i).trans (by gcongr; exacts [one_le_two, le i])⟩

theorem unlikely (h : Rare Φ (fun i => (Φ i).k) E) : Unlikely Φ E := h.weaken fun _ => Nat.div_le_self ..

theorem never (h : ∀ i x, ¬ E i x) : Rare Φ t E := ⟨_, .const 0, fun i => by simp [Pr_eq_zero (h i)]⟩

protected theorem or (hE : Rare Φ t E) (hF : Rare Φ t F) : Rare Φ t fun i x => E i x ∨ F i x := by
  obtain ⟨w, hw, bound⟩ := hE
  obtain ⟨w', hw', bound'⟩ := hF
  refine ⟨_, hw.add hw', fun i => ?_⟩
  rw [Nat.cast_add, add_div]
  exact (Pr_le_add fun _ => id).trans (add_le_add (bound i) (bound' i))

/-- The union bound. -/
protected theorem ex {E : ∀ i, A i → Point (Φ i).Var → Prop} (size : ∀ i, Fintype.card (A i) ≤ 2 ^ s i)
    {t' : ι → ℕ} (h : Rare (fun p : Σ i, A i => Φ p.1) (fun p => t' p.1) fun p => E p.1 p.2) (le : ∀ i, s i + t i ≤ t' i) :
    Rare Φ t fun i x => ∃ a, E i a x := by
  obtain ⟨w, ⟨c, hw⟩, bound⟩ := h
  refine ⟨_, Polylog.width.pow c, fun i => ?_⟩
  calc _ ≤ ∑ a, Pr (E i a) := Pr_le_meanSize (W := fun x a => E i a x) fun x ⟨a, ha⟩ => ⟨a, mem_univ a, ha⟩
    _ ≤ ∑ _ : A i, (((Φ i).k ^ c : ℕ) : ℝ) / 2 ^ (s i + t i) := sum_le_sum fun a _ => (bound ⟨i, a⟩).trans
        (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (hw ⟨i, a⟩)) (by positivity) (pow_le_pow_right₀ one_le_two (le i)))
    _ ≤ 2 ^ s i * ((((Φ i).k ^ c : ℕ) : ℝ) / 2 ^ (s i + t i)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size i) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end Rare

/-- For large `k`, an unlikely event can be avoided. -/
theorem Unlikely.avoid {E : ∀ i, Point (Φ i).Var → Prop} (h : Unlikely Φ E) : ∃ k₀, ∀ i, k₀ ≤ (Φ i).k → ∃ x, ¬ E i x := by
  obtain ⟨w, ⟨c, hw⟩, bound⟩ := h
  obtain ⟨j₀, large⟩ := Filter.eventually_atTop.1
    (((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).const_mul (8 ^ c : ℝ)).eventually
      (gt_mem_nhds (by simp : _ < (1 : ℝ))))
  refine ⟨4 * j₀ + 4, fun i le => exists_not_of_Pr_lt_one
    ((bound i).trans_lt (lt_of_le_of_lt ?_ (large ((Φ i).k / 4) (by omega))))⟩
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (hw i).trans (Nat.pow_le_pow_left (by omega) c)) (by positivity)

namespace Few
variable {X Y : ∀ i, Point (Φ i).Var → ℕ}

theorem mono (h : Few Φ X) (le : ∀ i x, Y i x ≤ X i x) : Few Φ Y := fun t ht =>
  let ⟨w, hw, rare⟩ := h t ht
  ⟨w, hw, rare.mono fun i x lt => lt.trans_le (le i x)⟩

theorem reindex {ι' : Type*} (h : Few Φ X) (f : ι' → ι) : Few (fun j => Φ (f j)) fun j => X (f j) := fun _ ⟨c, ht⟩ =>
  let ⟨_, hw, _, hw', bound⟩ := h _ (Polylog.width.pow c)
  ⟨_, hw.reindex f, _, hw'.reindex f, fun j => (bound (f j)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ one_le_two (ht j)))⟩

theorem of_le (n : ℕ) (le : ∀ i x, X i x ≤ n) : Few Φ X := fun _ _ => ⟨_, .const n, .never fun i x => (le i x).not_gt⟩

theorem add (hX : Few Φ X) (hY : Few Φ Y) : Few Φ fun i x => X i x + Y i x := fun t ht =>
  let ⟨_, hw, rare⟩ := hX t ht
  let ⟨_, hw', rare'⟩ := hY t ht
  ⟨_, hw.add hw', (rare.or rare').mono fun i x => by dsimp only; omega⟩

theorem mul (hX : Few Φ X) (hY : Few Φ Y) : Few Φ fun i x => X i x * Y i x := fun t ht =>
  let ⟨_, hw, rare⟩ := hX t ht
  let ⟨_, hw', rare'⟩ := hY t ht
  ⟨_, hw.mul hw', (rare.or rare').mono fun i x lt => by
    by_contra! le
    exact lt.not_ge (Nat.mul_le_mul le.1 le.2)⟩

theorem pow (h : Few Φ X) : ∀ n : ℕ, Few Φ fun i x => X i x ^ n
  | 0 => of_le 1 fun _ _ => le_rfl
  | n + 1 => (pow h n).mul h

/-- The largest of quasipolynomially many. -/
theorem sup {X : ∀ i, A i → Point (Φ i).Var → ℕ} (size : Quasipoly Φ fun i => Fintype.card (A i))
    (h : Few (fun p : Σ i, A i => Φ p.1) fun p => X p.1 p.2) : Few Φ fun i x => univ.sup fun a => X i a x := by
  intro t ht
  obtain ⟨s, hs, size⟩ := size.exponent
  obtain ⟨w, ⟨c, hw⟩, rare⟩ := h _ ((hs.add ht).reindex Sigma.fst)
  refine ⟨_, Polylog.width.pow c, (Rare.ex (E := fun i a x => w ⟨i, a⟩ < X i a x) size rare fun _ => le_rfl).mono
    fun i x lt => ?_⟩
  obtain ⟨a, -, lt⟩ := Finset.lt_sup_iff.1 lt
  exact ⟨a, (hw ⟨i, a⟩).trans_lt lt⟩

end Few
end RandomFrege
