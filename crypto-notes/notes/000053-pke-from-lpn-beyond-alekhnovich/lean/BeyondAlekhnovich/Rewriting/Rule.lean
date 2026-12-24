import BeyondAlekhnovich.Conventions.Assumption
import BeyondAlekhnovich.Conventions.Families
import BeyondAlekhnovich.Rewriting.Packing
import BeyondAlekhnovich.Rewriting.Entries

/-!
# The rewriting rule (Lemma 11.1)

Every entry of the matrix is an LPN sample, and the errors are packed into a matrix of low rank. The entries in blocks
at different distances get different secrets, so that they can be made uniform one distance at a time. The coordinates
of the box are simply the digits. This is coarser than in the paper, and changes only the constants.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- `T = ∑ ν, G ν ⊗ S ν + E` for some *secret factor* `S` and some *noise* `E` of rank at most `r`. -/
def Rewritten {M R₁ C₁ R₂ C₂ : Type} [Fintype M] [Fintype C₁] [Fintype C₂] (G : Fam M R₁ C₁) (r : ℝ)
    (T : R₁ × R₂ → C₁ × C₂ → F2) : Prop :=
  ∃ (S : Fam M R₂ C₂) (E : R₁ × R₂ → C₁ × C₂ → F2), RankLE E r ∧ ∀ x y, T x y = ∑ ν, G ν x.1 y.1 * S ν x.2 y.2 + E x y

/-- Terms that are zero may be added. -/
theorem Rewritten.pad {M M' R₁ C₁ R₂ C₂ : Type} [Fintype M] [Fintype M'] [DecidableEq M'] [Fintype C₁] [Fintype C₂]
    {G : Fam M R₁ C₁} {r r' : ℝ} {T : R₁ × R₂ → C₁ × C₂ → F2} (h : Rewritten G r T) (e : M ↪ M') (le : r ≤ r') :
    Rewritten (fun ν x y => ∑ m, (if e m = ν then 1 else 0) * G m x y) r' T := by
  obtain ⟨S, E, low, h⟩ := h
  refine ⟨Function.extend e S 0, E, low.mono le, fun x y => ?_⟩
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [e.injective.extend_apply]

/-- The squared distances in a box of dimension `h`. -/
abbrev Distance (h n : ℕ) : Type := Fin (h * (n + 1) ^ 2 + 1)

instance {h : ℕ} : PolyCard fun n => Distance h n := .fin (by fun_prop)

section
variable {ι κ M R₁ C₁ R₂ C₂ : Type} (Δ : R₁ → C₁ → M)

/-- The LPN instance and the sample that an entry of the matrix `i` is. There is one instance for each position in the
secret factor and each distance `Δ` in the public factor. Its samples are numbered by the positions in the public
factor. -/
def sampleOf (p : ι × (R₁ × R₂) × C₁ × C₂) : (ι × M × R₂ × C₂) × R₁ × C₁ :=
  ((p.1, Δ p.2.1.1 p.2.2.1, p.2.1.2, p.2.2.2), p.2.1.1, p.2.2.1)

theorem sampleOf_injective : Function.Injective (sampleOf (ι := ι) (R₂ := R₂) (C₂ := C₂) Δ) :=
  Function.LeftInverse.injective (g := fun w => (w.1.1, (w.2.1, w.1.2.2.1), w.2.2, w.1.2.2.2)) fun _ => rfl

/-- The public factor: its member `(t, i)` holds bit `i` of the public vectors `g` at the distance `t`, and is zero
elsewhere. -/
def publicFactor [DecidableEq M] (g : κ → R₁ × C₁ → F2) : Fam (M × κ) R₁ C₁ :=
  fun ν x y => (if Δ x y = ν.1 then 1 else 0) * g ν.2 (x, y)

/-- Step 3. Without their errors, the samples form a sum of Kronecker products. -/
theorem rewritten_of_samples [Fintype M] [DecidableEq M] [Fintype κ] [Fintype C₁] [Fintype C₂] {g : κ → R₁ × C₁ → F2}
    {T E : R₁ × R₂ → C₁ × C₂ → F2} {r : ℝ} (s : M × R₂ × C₂ → κ → F2) (low : RankLE E r)
    (h : ∀ x y, T x y = combine g (s (Δ x.1 y.1, x.2, y.2)) (x.1, y.1) + E x y) : Rewritten (publicFactor Δ g) r T := by
  refine ⟨fun ν x y => s (ν.1, x, y) ν.2, E, low, fun x y => ?_⟩
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  simp [publicFactor, combine, mul_comm]

end

/-- Steps 2 and 4. The errors are packed, and the samples are replaced in the order of their distances. -/
theorem rewriting_of_blocks {D : Type} [Fintype D] [DecidableEq D] {κ M R₁ C₁ R₂ C₂ : ℕ → Type} (ι : ℕ → Type)
    [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] [∀ n, Fintype (R₁ n)]
    [∀ n, Fintype (C₁ n)] [∀ n, Fintype (R₂ n)] [∀ n, Fintype (C₂ n)] [PolyCard ι] [PolyCard κ] [PolyCard M] [PolyCard R₁]
    [PolyCard C₁] [PolyCard R₂] [PolyCard C₂] {η : ℕ → ℝ} {m : ℕ → ℕ}
    (lpn : Hides (fun n => unif (κ n → R₁ n × C₁ n → F2)) fun n => bernoulliBits (R₁ n × C₁ n) (η n))
    (rate : ∀ᶠ n in atTop, 0 ≤ η n ∧ m n * η n ≤ 1 / 2)
    (row : ∀ n, R₁ n × R₂ n → D → Fin (n + 1)) (col : ∀ n, C₁ n × C₂ n → D → Fin (n + 1))
    (Δ : ∀ n, R₁ n → C₁ n → M n) (level : ∀ n, M n × R₂ n × C₂ n → ℕ)
    (additive : ∀ n x y, sqDist (row n x) (col n y) = level n (Δ n x.1 y.1, x.2, y.2))
    (small : ∀ᶠ n in atTop, SmallBlocks (fun p : (R₁ n × R₂ n) × C₁ n × C₂ n => (row n p.1, col n p.2)) (m n)) :
    CanLookUniform fun n (G : Fam (M n × κ n) (R₁ n) (C₁ n)) (T : ι n → R₁ n × R₂ n → C₁ n × C₂ n → F2) =>
      ∀ i, Rewritten G (classes (Fintype.card D) (n + 1) * n) (T i) := by
  choose cross higher low using fun n => packing_errors (row n) (col n) n
  have : PolyCard fun n => Fin (n + 1) := .fin (by fun_prop)
  have entries := lpn.entries (J := fun n => ι n × M n × R₂ n × C₂ n) (P := fun n => ι n × (R₁ n × R₂ n) × C₁ n × C₂ n)
    (fun n => sampleOf (Δ n)) (fun n => sampleOf_injective _) (fun n j => level n j.2)
    (fun n e p => cross n (fun q => e (p.1, q)) p.2)
    (fun n e e' p same => higher n _ _ _ fun q far => same (p.1, q) (by rwa [additive, additive] at far))
    (Negligible.inv_two_pow.poly_mul (PolyCard.card fun n => ι n × (D → Fin (n + 1)) × (D → Fin (n + 1))))
    ((small.and rate).mono fun n h => h.1.pr_crowded_le h.2.1 h.2.2 (ι n) n)
  refine entries.map 1 (.of_forall fun n =>
    ⟨publicFactor (Δ n), F2.linearMap (.mk' (fun T i x y => T (i, x, y)) fun _ _ => rfl),
    degLE_of_affine (by unfold publicFactor; fun_prop), fun T => ⟨fun p => T p.1 p.2.1 p.2.2, rfl⟩, ?_⟩)
  rintro g T ⟨s, e, few, hT⟩ i
  exact rewritten_of_samples (Δ n) (fun j => s (i, j)) (low n (fun q => e (i, q)) (few i)) fun x y =>
    (hT (i, x, y)).trans (add_assoc ..)

/-- Step 1. Blocks of `n ^ (4 * a)` entries are labelled by the points of a box. There is then one Kronecker product for
each distance and each bit of the LPN secret. -/
theorem rewriting_of_lpn {a h₁ h₂ r₁ c₁ r₂ c₂ : ℕ} {R₁ : Index r₁} {C₁ : Index c₁} (R₂ : Index r₂) (C₂ : Index c₂)
    (ι : ℕ → Type) {κ : ℕ → Type} [∀ n, Fintype (ι n)] [PolyCard ι] [∀ n, Fintype (κ n)] [PolyCard κ] {η : ℕ → ℝ}
    (lpn : Hides (fun n => unif (κ n → R₁ n × C₁ n → F2)) fun n => bernoulliBits (R₁ n × C₁ n) (η n))
    (rate : ∀ᶠ n in atTop, 0 ≤ η n ∧ (n : ℝ) ^ (4 * a) * η n ≤ 1 / 2) (le₁ : max r₁ c₁ ≤ h₁ + a) (le₂ : max r₂ c₂ ≤ h₂ + a) :
    CanLookUniform fun n (G : Fam (Distance h₁ n × κ n) (R₁ n) (C₁ n)) (T : ι n → R₁ n × R₂ n → C₁ n × C₂ n → F2) =>
      ∀ i, Rewritten G (classes (h₁ + h₂) (n + 1) * n) (T i) := by
  obtain ⟨u₁, hu₁⟩ := R₁.exists_blocks ((le_max_left ..).trans le₁)
  obtain ⟨v₁, hv₁⟩ := C₁.exists_blocks ((le_max_right ..).trans le₁)
  obtain ⟨u₂, hu₂⟩ := R₂.exists_blocks ((le_max_left ..).trans le₂)
  obtain ⟨v₂, hv₂⟩ := C₂.exists_blocks ((le_max_right ..).trans le₂)
  let row (n : ℕ) (x : R₁ n × R₂ n) := Sum.elim (u₁ n x.1) (u₂ n x.2)
  let col (n : ℕ) (y : C₁ n × C₂ n) := Sum.elim (v₁ n y.1) (v₂ n y.2)
  rw [show h₁ + h₂ = Fintype.card (Fin h₁ ⊕ Fin h₂) by simp]
  refine rewriting_of_blocks (M := Distance h₁) (m := fun n => n ^ (4 * a)) ι lpn
    (by simpa only [Nat.cast_pow] using rate) row col
    (fun n x y => ⟨sqDist (u₁ n x) (v₁ n y), (sqDist_lt ..).trans_eq (by rw [Fintype.card_fin])⟩)
    (fun n j => j.1.val + sqDist (u₂ n j.2.1) (v₂ n j.2.2)) (fun n x y => sqDist_elim ..) ?_
  filter_upwards [hu₁, hv₁, hu₂, hv₂] with n hu₁ hv₁ hu₂ hv₂
  rw [show n ^ (4 * a) = n ^ a * n ^ a * (n ^ a * n ^ a) by simp only [← pow_add]; exact congrArg _ (by omega)]
  exact (hu₁.prod hu₂ (row n) (· ∘ .inl) (· ∘ .inr) fun _ => ⟨rfl, rfl⟩).prod
    (hv₁.prod hv₂ (col n) (· ∘ .inl) (· ∘ .inr) fun _ => ⟨rfl, rfl⟩) _ Prod.fst Prod.snd fun _ => ⟨rfl, rfl⟩

/-- **Lemma 11.1.** Let the sides of the public factor have at most `h₁ + a` digits, and those of the secret factor at
most `h₂ + a`. Then `n ^ O(a + 1)` Kronecker products and noise of rank `n ^ (h₁ + h₂ + 4)` can look uniform, however
large `h₁` and `h₂` are. Polynomially many such matrices may share one public factor. -/
theorem rewriting (hard : Assumption) : ∃ c : ℕ, ∀ (a h₁ h₂ : ℕ) {r₁ c₁ r₂ c₂ : ℕ} (R₁ : Index r₁) (C₁ : Index c₁)
    (R₂ : Index r₂) (C₂ : Index c₂) (ι : ℕ → Type) [∀ n, Fintype (ι n)] [PolyCard ι],
    max r₁ c₁ ≤ h₁ + a → max r₂ c₂ ≤ h₂ + a →
    CanLookUniform fun n (G : Fam (Fin (n ^ (c * (a + 1)))) (R₁ n) (C₁ n)) (T : ι n → R₁ n × R₂ n → C₁ n × C₂ n → F2) =>
      ∀ i, Rewritten G ((n : ℝ) ^ (h₁ + h₂ + 4)) (T i) := by
  obtain ⟨σ, -, lpn⟩ := hard.lpn
  refine ⟨4 * σ + 3, fun a h₁ h₂ r₁ c₁ r₂ c₂ R₁ C₁ R₂ C₂ ι _ _ le₁ le₂ => ?_⟩
  obtain ⟨η, rate, lpn⟩ := lpn (fun n => n ^ (4 * a + 1)) 1
    (.of_forall fun n => (Nat.le_self_pow (Nat.succ_ne_zero _) n).trans (pow_one _).ge)
  have := PolyCard.fin ((PolyBounded.id.pow (4 * a + 1)).pow σ)
  refine (rewriting_of_lpn R₂ C₂ ι (lpn fun n => R₁ n × C₁ n) ?_ le₁ le₂).map 1 ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have two : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨(rate n).1, (mul_le_mul_of_nonneg_left (rate n).2 (by positivity)).trans ?_⟩
    rw [Nat.cast_pow, mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, pow_succ]
    gcongr
  · filter_upwards [classes_le (h₁ + h₂), eventually_ge_atTop (4 * h₁ + 1)] with n few large
    obtain ⟨e⟩ : Nonempty (Distance h₁ n × Fin ((n ^ (4 * a + 1)) ^ σ) ↪ Fin (n ^ ((4 * σ + 3) * (a + 1)))) := by
      have pos : 0 < n := by omega
      have distances : h₁ * (n + 1) ^ 2 + 1 ≤ n ^ 3 :=
        calc _ ≤ h₁ * (4 * n ^ 2) + n ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) (Nat.pow_pos pos)
          _ = (4 * h₁ + 1) * n ^ 2 := by ring
          _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ large
          _ = n ^ 3 := by ring
      refine Function.Embedding.nonempty_of_card_le ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      refine (Nat.mul_le_mul_right _ distances).trans ?_
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right pos (by nlinarith [Nat.zero_le σ, Nat.zero_le a])
    refine ⟨fun G ν x y => ∑ m, (if e m = ν then 1 else 0) * G m x y, .id, degLE_of_affine (by fun_prop),
      Function.surjective_id, fun G T h i => (h i).pad e ?_⟩
    exact_mod_cast (Nat.mul_le_mul_right n few).trans_eq (pow_succ ..).symm

end BeyondAlekhnovich
