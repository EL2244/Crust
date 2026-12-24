import EKEX.Geometry.Witt
import EKEX.Geometry.Counting
import EKEX.Geometry.Averaging

/-! # The images of two independent vectors are nearly independent

Under a uniform isometry, two vectors go to a uniform pair with the same norms and the same dot product. The graph of these
pairs is an expander, because two of its vertices have the expected number of common neighbours unless they are parallel. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode Classical

section
variable {α : Type} [Fintype α] {s : Finset α} {φ : α → ℝ}

/-- The quadratic form with the kernel `K`. -/
def quad (s : Finset α) (K : α → α → ℝ) (φ : α → ℝ) : ℝ := ∑ x ∈ s, ∑ y ∈ s, φ x * φ y * K x y

/-- A kernel that lives on a graph of small degree has a small form. -/
theorem quad_le_of_sparse {K : α → α → ℝ} {R : α → α → Prop} {c m : ℝ} (c0 : 0 ≤ c)
    (symm : ∀ x ∈ s, ∀ y ∈ s, R x y → R y x) (few : ∀ x ∈ s, (num fun y => y ∈ s ∧ R x y) ≤ m)
    (bound : ∀ x ∈ s, ∀ y ∈ s, |K x y| ≤ if R x y then c else 0) : quad s K φ ≤ c * m * ∑ x ∈ s, φ x ^ 2 :=
  calc _ ≤ ∑ x ∈ s, ∑ y ∈ s, ((if R x y then c * φ x ^ 2 / 2 else 0) + if R y x then c * φ y ^ 2 / 2 else 0) := by
        refine sum_le_sum fun x mx => sum_le_sum fun y my => ?_
        have b := bound x mx y my
        by_cases r : R x y
        · rw [ite_eq_left r, abs_le] at b
          rw [ite_eq_left r, ite_eq_left (symm x mx y my r)]
          linarith [mul_nonneg (sub_nonneg.2 b.1) (sq_nonneg (φ x - φ y)), mul_nonneg (sub_nonneg.2 b.2) (sq_nonneg (φ x + φ y))]
        · rw [ite_eq_right r, abs_nonpos_iff] at b
          rw [ite_eq_right r, ite_eq_right (mt (symm y my x mx) r), b]; simp
    _ ≤ _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun x y => if R y x then c * φ y ^ 2 / 2 else 0), ← sum_add_distrib, mul_sum]
        refine sum_le_sum fun x mx => ?_
        rw [sum_ite_num]
        linarith [mul_le_mul_of_nonneg_left (few x mx) (mul_nonneg c0 (sq_nonneg (φ x)))]

/-- A bound on the form of a graph by its numbers of common neighbours in a larger set `T`. -/
theorem quad_sq_le {T : α → Prop} (le : ∀ x ∈ s, T x) (R : α → α → Prop) (mean : ∑ x ∈ s, φ x = 0) (c : ℝ) :
    quad s (fun z x => if R z x then 1 else 0) φ ^ 2 ≤
      (∑ x ∈ s, φ x ^ 2) * quad s (fun x y => (num fun z => (T z ∧ R z x) ∧ R z y) - c) φ := by
  obtain ⟨t, ht⟩ : ∃ t : Finset α, ∀ a, a ∈ t ↔ T a := ⟨univ.filter T, by simp⟩
  have e : quad s (fun z x => if R z x then 1 else 0) φ = ∑ x ∈ s, φ x * ∑ y ∈ s, if R x y then φ y else 0 := by
    simp only [quad, mul_sum, mul_ite, mul_zero, mul_one]
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum_of_subset_of_nonneg (fun x m => (ht x).2 (le x m)) fun _ _ _ => sq_nonneg _).trans (le_of_eq ?_)
  simp only [sq, sum_mul_sum, quad]
  rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum, mean, mul_zero, zero_mul, sub_zero, sum_comm]; refine sum_congr rfl fun y _ => ?_
  simp only [and_assoc, ← ht]
  rw [← sum_ite_num]; refine sum_congr rfl fun u _ => ?_
  by_cases a : R u x <;> by_cases b : R u y <;> simp [a, b]

end

variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {W : Code p I} {x x' y : I → ZMod p} {t : ℝ}
  {s : Finset (I → ZMod p)} {φ : (I → ZMod p) → ℝ}

theorem parallel_symm (m : y ∈ W ⊔ line x) (n : y ∉ W) : x ∈ W ⊔ line y :=
  (eq_of_dim_le (sup_le le_sup_left (line_le.2 m)) (by rw [dim_sup_line n]; exact dim_sup_line_le ..)).ge
    (self_mem_sup_line W x)

theorem num_parallel_le (m : x ∈ W.dual) : (num fun y => y ∈ W.dual ∧ y ∈ W ⊔ line x) ≤ p ^ (hull W).dim * p := by
  refine (num_mono (Q := (· ∈ hull W ⊔ line x)) fun y k => ?_).trans ?_
  · obtain ⟨c, e⟩ := mem_sup_line.1 k.2
    exact mem_sup_line.2 ⟨c, e, sub_mem k.1 (Submodule.smul_mem _ c m)⟩
  · rw [num_mem, ← pow_succ]; exact p_pow_le (dim_sup_line_le ..)

theorem hull_small (large : (p : ℝ) ^ 4 ≤ t ^ 2 * p ^ room W) :
    (p : ℝ) ^ (hull W).dim * p ≤ t ^ 2 / p * (p ^ W.dual.dim / p / p) := by
  have q := p_pos (p := p)
  rw [show W.dual.dim = room W + (hull W).dim by have := room_add W; have := dim_add_dim_dual W; omega, pow_add]
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right large
    (show (0 : ℝ) ≤ p ^ (hull W).dim / p ^ 3 by positivity)).trans_eq ?_) <;> field_simp

/-- The edges of the graph: the dot product is `b`, and the vectors are independent over `W`. -/
def Adjacent (W : Code p I) (b : ZMod p) (x y : I → ZMod p) : Prop := y ⬝ᵥ x = b ∧ y ∉ W ⊔ line x

/-- The graph is an expander: its quadratic form is small on functions of mean zero. -/
theorem quad_adjacent_le (t0 : 0 ≤ t) (large : (p : ℝ) ^ 4 ≤ t ^ 2 * p ^ room W) (inside : ∀ x ∈ s, x ∈ W.dual ∧ x ∉ W)
    (mean : ∑ x ∈ s, φ x = 0) (b : ZMod p) :
    quad s (fun x y => if Adjacent W b x y then 1 else 0) φ ≤
      (t + t ^ 2 / p) * (p ^ W.dual.dim / p / p) * ∑ x ∈ s, φ x ^ 2 := by
  have q := p_pos (p := p)
  have symm : ∀ x ∈ s, ∀ y ∈ s, y ∈ W ⊔ line x → x ∈ W ⊔ line y := fun x _ y m k => parallel_symm k (inside y m).2
  have few (x) (m : x ∈ s) := ((num_mono (P := fun y => y ∈ s ∧ y ∈ W ⊔ line x) fun y k => ⟨(inside y k.1).1, k.2⟩).trans
    (num_parallel_le (inside x m).1)).trans (hull_small large)
  have one (x) (m : x ∈ s) : (num fun z => z ∈ W.dual ∧ x ⬝ᵥ z = b) = p ^ W.dual.dim / p := by
    simpa only [sub_zero] using num_dot (inside x m).2 0 b
  have N0 : (0 : ℝ) < p ^ W.dual.dim / p := by positivity
  generalize (p : ℝ) ^ W.dual.dim / p = N at *
  have common := quad_le_of_sparse (φ := φ) (K := fun x y => (num fun z => (z ∈ W.dual ∧ x ⬝ᵥ z = b) ∧ y ⬝ᵥ z = b) - N / p)
    N0.le symm few fun x mx y _ => by
      split
      · exact abs_sub_le_of_nonneg_of_le (num_nonneg _) ((num_mono fun _ k => k.1).trans (one x mx).le) (by positivity)
          (div_le_self N0.le (by linarith [p_large (p := p)]))
      · next n =>
        obtain ⟨d, m, o⟩ := exists_dot n
        obtain ⟨m, e⟩ := mem_dual_sup_line.1 m
        rw [num_shift (T := fun z => z ∈ W.dual ∧ x ⬝ᵥ z = b) (fun z c k =>
          ⟨add_mem k.1 (Submodule.smul_mem _ c m), by simp [k.2, e]⟩) o, one x mx, sub_self, abs_zero]
  have loops := quad_le_of_sparse (φ := φ)
    (K := fun x y => (if Adjacent W b x y then 1 else 0) - if y ⬝ᵥ x = b then 1 else 0) zero_le_one symm few
    fun x _ y _ => by by_cases a : y ⬝ᵥ x = b <;> by_cases k : y ∈ W ⊔ line x <;> simp [Adjacent, a, k]
  have square := quad_sq_le (T := (· ∈ W.dual)) (fun x m => (inside x m).1) (fun z x => x ⬝ᵥ z = b) mean (N / p)
  have V0 : 0 ≤ ∑ x ∈ s, φ x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ x ∈ s, φ x ^ 2 = V at *
  have all : quad s (fun x y => if y ⬝ᵥ x = b then 1 else 0) φ ≤ t * (N / p) * V :=
    le_of_abs_le (abs_le_of_sq_le_sq (le_of_eq_of_le (by congr!)
      ((square.trans (mul_le_mul_of_nonneg_left common V0)).trans_eq (by ring))) (by positivity))
  simp only [quad, mul_sub, sum_sub_distrib] at loops all ⊢
  linarith

/-- Every vertex has at least about the expected number of neighbours of each norm. -/
theorem le_num_adjacent (t0 : 0 ≤ t) (large : (p : ℝ) ^ 4 ≤ t ^ 2 * p ^ room W) (m : x ∈ W.dual) (n : x ∉ W) (b c : ZMod p) :
    (1 - (t + t ^ 2 / p)) * (p ^ W.dual.dim / p / p) ≤ num fun y => y ∈ W.dual ∧ y ⬝ᵥ y = c ∧ Adjacent W b x y := by
  have q := p_pos (p := p)
  obtain ⟨z, mz, ez⟩ : ∃ z ∈ W.dual, x ⬝ᵥ z = b :=
    let ⟨d, k, o⟩ := exists_dot n; ⟨(b / (x ⬝ᵥ d)) • d, Submodule.smul_mem _ _ k, by simp [o]⟩
  have r : room W ≤ room (W ⊔ line x) + 2 := by have := room_sup_line m n; split at this <;> omega
  have a := (abs_le.1 (abs_num_norm_sub_le (W := W ⊔ line x) (t := t / p) (by positivity) (by
    refine le_of_mul_le_mul_right (a := (p : ℝ) ^ 4) ?_ (by positivity)
    rw [one_mul]; refine (large.trans (mul_le_mul_of_nonneg_left (p_pow_le r) (sq_nonneg t))).trans_eq ?_
    rw [pow_add]; field_simp) z c)).1
  have e : (p : ℝ) ^ (dual (W ⊔ line x)).dim = p ^ W.dual.dim / p := by
    rw [eq_div_iff q.ne', ← pow_succ]; congr 1
    have := dim_add_dim_dual W; have := dim_add_dim_dual (W ⊔ line x); have := dim_sup_line n; omega
  have k := num_le_add (P := fun y => y - z ∈ dual (W ⊔ line x) ∧ y ⬝ᵥ y = c) (Q := fun y => y ∈ W.dual ∧ y ∈ W ⊔ line x)
    (E := fun y => y ∈ W.dual ∧ y ⬝ᵥ y = c ∧ Adjacent W b x y) fun y k o => by
      obtain ⟨u, v⟩ := mem_dual_sup_line.1 k.1
      have my := (W.dual.sub_mem_iff_left mz).1 u
      rw [dotProduct_sub, sub_eq_zero, ez, dotProduct_comm] at v
      exact ⟨my, k.2, v, fun l => o ⟨my, l⟩⟩
  rw [e, div_mul_eq_mul_div, mul_div_assoc] at a
  linarith [(num_parallel_le m).trans (hull_small large)]

/-- **Two vectors.** A function of mean zero has almost no correlation between the images of `x` and `x'`. -/
theorem ex_mul_le_of_independent (t0 : 0 ≤ t) (t1 : t ≤ 1 / 37) (large : (p : ℝ) ^ 4 ≤ t ^ 2 * p ^ room W)
    (m : x ∈ W.dual) (n : x ∉ W) (like : Like W x x') (apart : x' ∉ W ⊔ line x)
    (mean : ((fixing W).ex fun g => φ (g • x)) = 0) :
    ((fixing W).ex fun g => φ (g • x) * φ (g • x')) ≤ 1.03 * t * (fixing W).ex fun g => φ (g • x) ^ 2 := by
  have q := p_large (p := p)
  obtain ⟨s, hs⟩ : ∃ s : Finset (I → ZMod p), ∀ z, z ∈ s ↔ Like W x z := ⟨univ.filter (Like W x), by simp⟩
  have orbit (z) := (hs z).trans (like_iff n z)
  have inside (z) (k : z ∈ s) : z ∈ W.dual ∧ z ∉ W := ⟨(W.dual.sub_mem_iff_left m).1 ((hs z).1 k).1, ((hs z).1 k).2.2⟩
  have mem {g z} (a : Fixes W g) (k : z ∈ s) : g • z ∈ s := by
    obtain ⟨l, b, rfl⟩ := (orbit z).1 k; exact (orbit _).2 ⟨g * l, a.mul b, mul_smul ..⟩
  have mx : x ∈ s := (orbit x).2 ⟨1, fixes_one, rfl⟩
  have keep {g z z'} (a : Fixes W g) (r : Adjacent W (x' ⬝ᵥ x) z z') : Adjacent W (x' ⬝ᵥ x) (g • z) (g • z') :=
    ⟨(dot_smul ..).trans r.1, by rw [← smul_line, ← a.smul_of_le le_rfl, ← smul_sup, smul_mem_smul]; exact r.2⟩
  obtain ⟨edges, he⟩ : ∃ e, e = (s ×ˢ s).filter fun a => Adjacent W (x' ⬝ᵥ x) a.1 a.2 := ⟨_, rfl⟩
  have pairs (a) : a ∈ edges ↔ ∃ g, Fixes W g ∧ g • (x, x') = a := by
    rw [he, mem_filter, mem_product]; constructor
    · rintro ⟨⟨u, v⟩, r⟩
      obtain ⟨g, w, e⟩ := (orbit _).1 u
      have r := keep w.inv r
      rw [← e, inv_smul_smul] at r
      have l := (hs _).1 (mem w.inv v)
      obtain ⟨k, b, f⟩ := witt_vector (W := W ⊔ line x) (x := x') (y := g⁻¹ • a.2)
        (mem_dual_sup_line.2 ⟨by simpa only [sub_sub_sub_cancel_right] using sub_mem like.1 l.1,
          dot_flip (by rw [sub_dotProduct, r.1, sub_self])⟩) (like.2.1.trans l.2.1.symm) apart r.2
      exact ⟨g * k, w.mul (b.mono le_sup_left),
        Prod.ext (by simp [mul_smul, b x (self_mem_sup_line W x), e]) (by simp [mul_smul, f])⟩
    · rintro ⟨g, w, rfl⟩; exact ⟨⟨mem w mx, mem w ((hs _).2 like)⟩, keep w ⟨rfl, apart⟩⟩
  have total {Ω : Type} [MulAction (Isom p I) Ω] [Fintype Ω] [Inhabited Ω] {u : Finset Ω} {a : Ω}
      (o : ∀ b, b ∈ u ↔ ∃ g, Fixes W g ∧ g • a = b) (ψ : Ω → ℝ) :
      ∑ z ∈ u, ψ z = ((fixing W).ex fun g => ψ (g • a)) * #u := by
    have k : a ∈ u := (o a).2 ⟨1, fixes_one, one_smul ..⟩
    rw [← Law.ex_map _ (fun g : Isom p I => g • a) ψ, fixing_orbit o, ex_uniformOn ⟨a, k⟩]
    simp [num_eq_sum, ne_empty_of_mem k]
  have form (ψ : (I → ZMod p) → ℝ) :
      quad s (fun y z => if Adjacent W (x' ⬝ᵥ x) y z then 1 else 0) ψ = ∑ a ∈ edges, ψ a.1 * ψ a.2 := by
    simp only [he, sum_filter, sum_product, quad, mul_ite, mul_one, mul_zero]
  have size : #s * ((1 - (t + t ^ 2 / p)) * (p ^ W.dual.dim / p / p)) ≤ #edges := by
    have e := form fun _ => 1
    simp only [quad, one_mul, sum_ite_num, sum_const, nsmul_eq_mul, mul_one] at e
    rw [← e, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun z k => (le_num_adjacent t0 large (inside z k).1 (inside z k).2 _ (x ⬝ᵥ x)).trans
      (num_mono fun y l => ⟨(hs y).2 ⟨sub_mem l.1 m, l.2.1, mt Submodule.mem_sup_left l.2.2.2⟩, l.2.2⟩)
  have b := quad_adjacent_le (φ := φ) t0 large inside (by rw [total orbit, mean, zero_mul]) (x' ⬝ᵥ x)
  rw [form, total pairs, total orbit] at b
  have s0 : (0 : ℝ) < #s := by exact_mod_cast card_pos.2 ⟨x, mx⟩
  have N0 : (0 : ℝ) < p ^ W.dual.dim / p / p := by positivity
  have V0 := (fixing W).ex_nonneg _ fun g => sq_nonneg (φ (g • x))
  have u : t + t ^ 2 / p ≤ 1.001 * t := by
    have : t ^ 2 / p ≤ 0.001 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith only [t0, t1, q]
    linarith
  have v : t + t ^ 2 / p ≤ 1.03 * t * (1 - (t + t ^ 2 / p)) := by
    linarith [mul_le_mul_of_nonneg_left (show t + t ^ 2 / p ≤ 1.001 / 37 by linarith) t0]
  refine le_of_mul_le_mul_right (b.trans ?_) ((mul_pos s0 (mul_pos (by linarith) N0)).trans_le size)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by positivity))
  linarith [mul_le_mul_of_nonneg_right v (mul_nonneg N0.le (mul_nonneg V0 s0.le))]

/-- The same for a function on any space on which the isometries act: if only the image of `x` matters to it, and its
average is zero, then it is nearly orthogonal to its image under an isometry that moves `x` off its line. -/
theorem Stable.near_orthogonal {Ω : Type} [MulAction (Isom p I) Ω] {μ : Law Ω} (stable : Stable W μ) {f : Ω → ℝ} {e : ℕ}
    {k : Isom p I} (large : 6 + e ≤ room W) (m : x ∈ W.dual) (n : x ∉ W) (inv : Invariant (W ⊔ line x) f)
    (mean : ∀ ω, average W f ω = 0) (a : Fixes W k) (apart : k • x ∉ W ⊔ line x) :
    (μ.ex fun ω => f ω * f (k⁻¹ • ω)) ≤ 1.03 / (p * 6 ^ e) * μ.ex fun ω => f ω ^ 2 := by
  have q := p_large (p := p)
  rw [← stable.ex_average, ← stable.ex_average fun ω => f ω ^ 2, ← Law.ex_const_mul]
  refine μ.ex_mono fun ω => ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : (I → ZMod p) → ℝ, ∀ g, Fixes W g → φ (g • x) = f (g⁻¹ • ω) := by
    refine ⟨fun z => f ((epsilon fun g => Fixes W g ∧ g • x = z)⁻¹ • ω), fun g b => ?_⟩
    obtain ⟨c, e⟩ := epsilon_spec (p := fun l => Fixes W l ∧ l • x = g • x) ⟨g, b, rfl⟩
    rw [← inv _ ((c.inv.mul b).sup_line (by rw [mul_smul, inv_smul_eq_iff, e])) (g⁻¹ • ω), mul_smul, smul_inv_smul]
  have turn (F : Ω → ℝ) : average W F ω = (fixing W).ex fun g => F (g⁻¹ • ω) := (fixing_inv W fun g => F (g • ω)).symm
  have := ex_mul_le_of_independent (t := 1 / (p * 6 ^ e)) (φ := φ) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (q.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))))
    (by
      rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity)]
      calc ((p : ℝ) * (6 : ℝ) ^ e) ^ 2 * (p : ℝ) ^ 4 = (p : ℝ) ^ 6 * ((6 : ℝ) ^ 2) ^ e := by rw [pow_right_comm 6 2 e]; ring
        _ ≤ (p : ℝ) ^ 6 * (p : ℝ) ^ e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) e) (by positivity)
        _ ≤ (p : ℝ) ^ room W := by rw [← pow_add]; exact p_pow_le large)
    m n ((like_iff n _).2 ⟨k, a, rfl⟩) apart ((fixing_congr hφ).trans ((turn f).symm.trans (mean ω)))
  rw [turn, turn, div_eq_mul_one_div]
  refine le_of_eq_of_le (fixing_congr fun g b => ?_) (this.trans_eq (congrArg _ (fixing_congr fun g b => by rw [hφ g b])))
  rw [hφ g b, ← mul_smul g, hφ _ (b.mul a), mul_inv_rev, mul_smul]

end EKEX.Geometry
