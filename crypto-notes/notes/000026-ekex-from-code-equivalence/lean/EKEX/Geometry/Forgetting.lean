import EKEX.Geometry.Planes

/-! # Forgetting dimensions

Each isotropic dimension of a random subspace that is forgotten divides the variance of a function of the subspace by `p`.
Build the subspace from orthogonal vectors, and look at the variance that each of them adds. Two consecutive vectors span a
plane, so the first adds much less than the second. Hence the increments grow geometrically, and nearly all of the variance
comes with the last vector.

The subspace need not be isotropic, and the isometries may have to fix a space `W`. So this one theorem is the paper's lemma
on flags, its version in a degenerate space, and its lemma on functions of sums of pairs. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I Ω : Type} [Fintype I] [MulAction (Isom p I) Ω] {μ : Law Ω} {W U U' : Code p I}
  {v w : I → ZMod p} {f : Ω → ℝ} {e j D : ℕ}

/-- What is left of a variance after `D` dimensions are forgotten, if the subspace leaves `j ≥ 2` dimensions of room. -/
def forgetting (p j D : ℕ) : ℝ := 1.1 * (1 + 1.2 / 6 ^ (j - 2)) / p ^ D

theorem forgetting_pos (j D : ℕ) : 0 < forgetting p j D := by have := p_pos (p := p); unfold forgetting; positivity

theorem forgetting_le (j D : ℕ) : forgetting p j D ≤ 2.42 := by
  refine (div_le_self (by positivity) (by simpa using p_pow_le (p := p) D.zero_le)).trans ?_
  linarith [div_le_self (show (0 : ℝ) ≤ 1.2 by norm_num) (one_le_pow₀ (n := j - 2) (show (1 : ℝ) ≤ 6 by norm_num))]

/-- The last vector of an orthogonal basis, chosen isotropic if that is possible. -/
theorem exists_last (n : U.dim ≠ 0) : ∃ (V : Code p I) (v : I → ZMod p), U = V ⊔ line v ∧ Extends V v ∧
    (v ⬝ᵥ v = 0 ∨ v ⬝ᵥ v ≠ 0 ∧ hull U = ⊥) := by
  have split {v y} (m : v ∈ U) (o : y ⬝ᵥ v ≠ 0) : U = U ⊓ (line y).dual ⊔ line v :=
    le_antisymm (fun x k => mem_sup_line.2 ⟨(y ⬝ᵥ x) / (y ⬝ᵥ v),
      Submodule.mem_inf.2 ⟨sub_mem k (U.smul_mem _ m), mem_dual_line.2 (by simp [o])⟩⟩) (sup_le inf_le_left (line_le.2 m))
  by_cases d : (hull U).dim = 0
  · obtain ⟨v, m, o⟩ : ∃ v ∈ U, v ⬝ᵥ v ≠ 0 := by
      by_contra! all
      refine n (Nat.le_zero.1 (d ▸ dim_mono (Y := hull U) (le_inf le_rfl fun x m y k => ?_)))
      have := all _ (add_mem m k)
      simp only [add_dotProduct, dotProduct_add, all x m, all y k, dotProduct_comm x y] at this
      exact (mul_eq_zero.1 (by linear_combination this)).resolve_left two_ne_zero
    exact ⟨_, v, split m o, ⟨fun x k => dot_flip (mem_dual_line.1 k.2), fun k => o (mem_dual_line.1 k.2)⟩,
      .inr ⟨o, eq_bot_of_dim d⟩⟩
  · obtain ⟨v, m, k⟩ := exists_of_dim_lt (X := ⊥) (Y := hull U) (by rw [dim_bot]; omega)
    obtain ⟨y, -, o⟩ := exists_dot k
    rw [dotProduct_comm] at o
    exact ⟨_, v, split m.1 o, ⟨fun x k => m.2 x k.1, fun k => o (mem_dual_line.1 k.2)⟩, .inl (m.2 v m.1)⟩

/-- The average of `f` given the vectors of `U` does not depend on the choice of a basis of `U`. -/
def Spans (W : Code p I) (f : Ω → ℝ) (U : Code p I) : Prop :=
  ∀ s, Fixes W s → s • U = U → ∀ ω, average (W ⊔ U) f (s • ω) = average (W ⊔ U) f ω

theorem Spans.down (S : Spans W f (U ⊔ line w)) (ext : Extends (W ⊔ U) w) : Spans W f U := fun s a e ω => by
  have both : s • (W ⊔ U) = W ⊔ U := by rw [smul_sup, e, a.smul_of_le le_rfl]
  obtain ⟨k, b, back⟩ := witt_vector (W := W ⊔ U) (x := s • w) (y := w)
    (sub_mem (by rw [← both, ← smul_dual]; exact smul_mem_smul.2 ext.orth) ext.orth) (dot_smul ..)
    (by rw [← both, smul_mem_smul]; exact ext.outside) ext.outside
  have := average_conj (k * s) (W ⊔ U) (average (W ⊔ (U ⊔ line w)) f) ω
  simp only [S (k * s) ((b.mono le_sup_left).mul a) (by
    rw [smul_sup, smul_line, mul_smul, mul_smul, back, e, b.smul_of_le le_sup_right])] at this
  rwa [mul_smul, both, b.smul_of_le le_rfl, average_average (sup_le_sup_left le_sup_left W), mul_smul,
    invariant_average _ _ k b] at this

theorem Spans.plane (S : Spans W f (U ⊔ line v ⊔ line w)) (a : Extends (W ⊔ U) v) (b : Extends (W ⊔ (U ⊔ line v)) w) :
    OfPlane (W ⊔ U) v w (average (W ⊔ (U ⊔ line v ⊔ line w)) f) :=
  ⟨a, by rwa [sup_assoc], fun s k sv sw => S s (k.mono le_sup_left) (eq_of_dim_le (by
    rw [sup_assoc, smul_sup, smul_sup, smul_line, smul_line, k.smul_of_le le_sup_right]
    exact sup_le_sup_left (sup_le (line_le.2 sv) (line_le.2 sw)) U) (dim_smul ..).ge)⟩

/-- The variance that the vectors of `U` account for. -/
def explained (μ : Law Ω) (W : Code p I) (f : Ω → ℝ) (U : Code p I) : ℝ := μ.variance (average (W ⊔ U) f)

theorem explained_first : μ.variance (average (W ⊔ U ⊔ line v) (average (W ⊔ (U ⊔ line v ⊔ line w)) f)) =
    explained μ W f (U ⊔ line v) := by
  rw [sup_assoc W, average_average (sup_le_sup_left le_sup_left W)]; rfl

theorem explained_base : μ.variance (average (W ⊔ U) (average (W ⊔ (U ⊔ line v ⊔ line w)) f)) = explained μ W f U := by
  rw [average_average (sup_le_sup_left (le_sup_left.trans le_sup_left) W)]; rfl

section
variable (stable : Stable W μ)
include stable

theorem explained_mono (le : U ≤ U') : explained μ W f U ≤ explained μ W f U' :=
  (stable.mono le_sup_left).variance_average_mono (sup_le_sup_left le W) f

/-- All earlier vectors together account for much less than the next one adds. -/
theorem explained_le_increment (base : explained μ W f ⊥ = 0) (orth : U ≤ W.dual) (apart : Disjoint W U)
    (S : Spans W f (U ⊔ line w)) (ext : Extends (W ⊔ U) w) (large : 4 + e ≤ room (W ⊔ U))
    (deep : 9 ≤ room (W ⊔ U) + 2 * (hull U).dim) :
    (w ⬝ᵥ w = 0 ∨ hull U = ⊥ → explained μ W f U ≤ 0.066 * (explained μ W f (U ⊔ line w) - explained μ W f U)) ∧
    (w ⬝ᵥ w = 0 → p * explained μ W f U ≤ 1.1 * (1 + 1.2 / 6 ^ e) * (explained μ W f (U ⊔ line w) - explained μ W f U)) := by
  induction d : U.dim generalizing U w with
  | zero =>
    obtain rfl := eq_bot_of_dim d
    have : 0 ≤ explained μ W f (⊥ ⊔ line w) := Law.variance_nonneg ..
    rw [base, sub_zero, mul_zero]; exact ⟨fun _ => by positivity, fun _ => by positivity⟩
  | succ n ih =>
    obtain ⟨V, v, rfl, last, kind⟩ := exists_last (U := U) (by omega)
    have next : Extends (W ⊔ V) v := ⟨by rw [dual_sup]; exact ⟨orth (self_mem_sup_line V v), last.orth⟩, fun m => by
      obtain ⟨x, mx, y, my, e⟩ := Submodule.mem_sup.1 m
      obtain rfl := Submodule.disjoint_def.1 apart x mx
        (eq_sub_of_add_eq e ▸ sub_mem (self_mem_sup_line V v) (Submodule.mem_sup_left my))
      exact last.outside (by rwa [← e, zero_add])⟩
    have r := room_sup_line next.orth next.outside
    have r' := room_sup_line last.orth last.outside
    have := room_add V; have := room_add (V ⊔ line v); have := dim_sup_line last.outside
    rw [sup_assoc] at r
    have P := S.plane next ext
    have earlier := (ih (le_sup_left.trans orth) (apart.mono_right le_sup_left) (S.down ext) next (by omega)
      (by split_ifs at r r' <;> omega) (by omega)).1 (kind.imp_right fun k =>
        (sup_eq_bot_iff.1 (hull_sup (le_dual_comm.1 (line_le.2 last.orth)) ▸ k.2)).1)
    have lo := sub_nonneg.2 (explained_mono (f := f) stable (le_sup_left : V ≤ V ⊔ line v))
    have hi := sub_nonneg.2 (explained_mono (f := f) stable (le_sup_left : V ⊔ line v ≤ V ⊔ line v ⊔ line w))
    have q := mul_le_mul_of_nonneg_right (p_large (p := p)) lo
    have scaled := mul_le_mul_of_nonneg_left earlier (p_pos (p := p)).le
    have y0 := mul_nonneg (show (0 : ℝ) ≤ 1 / 6 ^ e by positivity) hi
    have y1 := mul_le_of_le_one_left hi (div_le_self zero_le_one (one_le_pow₀ (n := e) (show (1 : ℝ) ≤ 6 by norm_num)))
    rw [div_eq_mul_one_div 1.2]
    by_cases ww : w ⬝ᵥ w = 0
    · rcases kind with vv | ⟨vv, flat⟩
      · have b := P.isotropic (e := e) (stable.mono le_sup_left) (by rw [ite_eq_left vv] at r; omega) vv ww
        rw [explained_first, explained_base, div_eq_mul_one_div, ← explained] at b
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · have b := P.degenerate (stable.mono le_sup_left) (by rw [ite_eq_right vv] at r; rw [flat, dim_bot] at deep; omega) ww
        rw [explained_first, explained_base, ← explained] at b
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · refine ⟨fun k => ?_, (absurd · ww)⟩
      have flat : (hull (V ⊔ line v)).dim = 0 := by rw [k.resolve_left ww, dim_bot]
      have vv : v ⬝ᵥ v ≠ 0 := fun vv => by rw [ite_eq_left vv] at r'; omega
      have b := P.regular (stable.mono le_sup_left) (by omega) vv ww
      rw [explained_first, explained_base, ← explained] at b
      linarith

omit stable in
theorem exists_next (orth : U' ≤ W.dual) (apart : Disjoint W U') (le : U ≤ U') (radical : U' ≤ U ⊔ U'.dual)
    (lt : U.dim < U'.dim) : ∃ w ∈ U', Extends (W ⊔ U) w ∧ w ⬝ᵥ w = 0 := by
  obtain ⟨x, m, n⟩ := exists_of_dim_lt lt
  obtain ⟨u, mu, w, mw, rfl⟩ := Submodule.mem_sup.1 (radical m)
  have k := (U'.add_mem_iff_right (le mu)).1 m
  refine ⟨w, k, ⟨by rw [dual_sup]; exact ⟨orth k, dual_le_dual le mw⟩, fun t => n (add_mem mu ?_)⟩, mw w k⟩
  obtain ⟨a, ma, b, mb, rfl⟩ := Submodule.mem_sup.1 t
  rwa [Submodule.disjoint_def.1 apart a ma ((U'.add_mem_iff_left (le mb)).1 k), zero_add]

/-- An isotropic vector that is followed by `D` more adds at most about `p ^ (-D)` of the variance. -/
theorem increment_le (orth : U' ≤ W.dual) (apart : Disjoint W U') (S : Spans W f U') (le : U ≤ U') (m : v ∈ U')
    (radical : U' ≤ U ⊔ U'.dual) (d : U'.dim = U.dim + (D + 1)) (ext : Extends (W ⊔ U) v) (vv : v ⬝ᵥ v = 0)
    (large : e + 4 + 2 * D ≤ room (W ⊔ U)) :
    Spans W f (U ⊔ line v) ∧ p ^ D * (1 + 1.2 / 6 ^ (e + 2 * D)) * (explained μ W f (U ⊔ line v) - explained μ W f U) ≤
      (1 + 1.2 / 6 ^ e) * explained μ W f U' := by
  induction D generalizing U v with
  | zero =>
    obtain rfl := eq_of_dim_le (sup_le le (line_le.2 m)) (by rw [dim_sup_line (mt Submodule.mem_sup_right ext.outside), d])
    rw [pow_zero, one_mul]
    exact ⟨S, mul_le_mul_of_nonneg_left (sub_le_self _ (Law.variance_nonneg ..)) (by positivity)⟩
  | succ D ih =>
    have dv := dim_sup_line (mt Submodule.mem_sup_right ext.outside : v ∉ U)
    have le' := sup_le le (line_le.2 m)
    have radical' := radical.trans (sup_le_sup_right (le_sup_left : U ≤ U ⊔ line v) _)
    obtain ⟨w, mw, next, ww⟩ := exists_next orth apart le' radical' (by omega)
    have r := room_sup_line ext.orth ext.outside
    rw [ite_eq_left vv, sup_assoc] at r
    obtain ⟨S', bound⟩ := ih le' mw radical' (by omega) next ww (by omega)
    have b := (S'.plane ext next).isotropic (e := e + 2 * D) (stable.mono le_sup_left) (by omega) vv ww
    rw [explained_first, explained_base, ← explained] at b
    refine ⟨S'.down next, le_trans ?_ bound⟩
    have hi := sub_nonneg.2 (explained_mono (f := f) stable (le_sup_left : U ⊔ line v ≤ U ⊔ line v ⊔ line w))
    have y0 : (0 : ℝ) ≤ 1 / 6 ^ (e + 2 * D) := by positivity
    have y1 : (1 : ℝ) / 6 ^ (e + 2 * D) ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    have q := p_pos (p := p)
    rw [div_eq_mul_one_div] at b
    rw [show (1.2 : ℝ) / 6 ^ (e + 2 * (D + 1)) = 1 / 6 ^ (e + 2 * D) / 30 by rw [Nat.mul_succ, ← add_assoc, pow_add _ _ 2]; ring,
      div_eq_mul_one_div 1.2]
    generalize (1 : ℝ) / 6 ^ (e + 2 * D) = y at *
    have c : (1 + y / 30) * (1 + 1.12 * y) ≤ 1 + 1.2 * y := by nlinarith only [y0, y1]
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (p : ℝ) ^ D * (1 + y / 30) by positivity),
      mul_le_mul_of_nonneg_left c (mul_nonneg (pow_pos q D).le hi)]

theorem explained_le (base : explained μ W f ⊥ = 0) (orth : U' ≤ W.dual) (apart : Disjoint W U') (S : Spans W f U')
    (le : U ≤ U') (radical : U' ≤ U ⊔ U'.dual) (d : U'.dim = U.dim + D) (two : 2 ≤ j) (large : j + 2 * D ≤ room (W ⊔ U))
    (deep : 9 ≤ j + 2 * D + 2 * (hull U).dim) : explained μ W f U ≤ forgetting p j D * explained μ W f U' := by
  have q := p_pos (p := p)
  rw [forgetting, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  cases D with
  | zero =>
    have a : 0 ≤ explained μ W f U' := Law.variance_nonneg ..
    rw [pow_zero]
    linarith [explained_mono (f := f) stable le, mul_nonneg (show (0 : ℝ) ≤ 1.2 / 6 ^ (j - 2) by positivity) a]
  | succ D =>
    obtain ⟨w, m, ext, ww⟩ := exists_next orth apart le radical (by omega)
    obtain ⟨S', later⟩ := increment_le (e := j - 2) stable orth apart S le m radical d ext ww (by omega)
    have first := (explained_le_increment (e := j - 2 + 2 * D) stable base (le.trans orth) (apart.mono_right le) S' ext
      (by omega) (by omega)).2 ww
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left first (pow_pos q D).le]

end

/-- `U'` is `U` with `D` more dimensions, all orthogonal to the whole of `U'`. It lies beyond `W` and leaves room `j ≥ 2`. -/
structure Forgets (W U U' : Code p I) (j D : ℕ) : Prop where
  orth : U' ≤ W.dual
  apart : Disjoint W U'
  le : U ≤ U'
  radical : U' ≤ U ⊔ U'.dual
  dim : U'.dim = U.dim + D
  two : 2 ≤ j
  room : j + 2 * D ≤ room (W ⊔ U)
  deep : 9 ≤ j + 2 * D + 2 * (hull U).dim

variable {φ ψ : Isom p I → ℝ}

/-- From functions on a space to functions of the isometry itself. -/
theorem variance_le_of_explained {c : ℝ} (c0 : 0 ≤ c)
    (bound : ∀ f : Isom p I → ℝ, explained (fixing W) W f ⊥ = 0 → Spans W f U' →
      explained (fixing W) W f U ≤ c * explained (fixing W) W f U')
    (symm : ∀ g s, Fixes W g → Fixes W s → s • U' = U' → ψ (g * s) = ψ g) :
    ((fixing W).variance fun g => (fixing (W ⊔ U)).ex fun k => ψ (g * k)) ≤ c * (fixing W).variance ψ := by
  classical
  let f (g : Isom p I) : ℝ := if Fixes W g then ψ g⁻¹ else 0
  have flip {a b : Isom p I → ℝ} (e : ∀ g, Fixes W g → a g⁻¹ = b g) : (fixing W).variance a = (fixing W).variance b := by
    rw [Law.variance_eq, Law.variance_eq, ← fixing_inv W a, ← fixing_inv W fun g => a g ^ 2, fixing_congr e,
      fixing_congr (φ := fun g => a g⁻¹ ^ 2) (ψ := fun g => b g ^ 2) fun g k => congrArg (· ^ 2) (e g k)]
  have kept (s : Isom p I) (a : Fixes W s) (e : s • U' = U') (g : Isom p I) : f (s • g) = f g := by
    by_cases b : Fixes W g
    · simp [f, b, a.mul b, symm _ _ b.inv a.inv (inv_smul_eq_iff.2 e.symm)]
    · simp [f, b, show ¬Fixes W (s * g) from fun k => b (by simpa using a.inv.mul k)]
  have bound := bound f
    (by rw [explained, sup_bot_eq, flip (b := fun _ => average W f 1) fun g a => by
      simpa using invariant_average W f _ a.inv 1, Law.variance_const])
    fun s a e g => by simpa only [smul_sup, e, a.smul_of_le le_rfl, kept s a e] using average_conj s (W ⊔ U') f g
  rw [← flip (a := f) (b := ψ) fun g a => by simp [f, a.inv], ← flip (a := average (W ⊔ U) f) fun g a => ?_]
  · exact bound.trans (mul_le_mul_of_nonneg_left (((stable_fixing W).mono le_sup_left).variance_average_le f) c0)
  rw [average, ← fixing_inv]
  exact fixing_congr fun k b => by simp [f, (b.mono le_sup_left).inv.mul a.inv]

/-- **Forgetting dimensions.** Let `ψ g` depend only on the space `g • U'`. Its mean given the images of the vectors of `U`
has at most about `p ^ (-D)` times its variance. -/
theorem Forgets.variance_le (F : Forgets W U U' j D) (symm : ∀ g s, Fixes W g → Fixes W s → s • U' = U' → ψ (g * s) = ψ g) :
    ((fixing W).variance fun g => (fixing (W ⊔ U)).ex fun k => ψ (g * k)) ≤ forgetting p j D * (fixing W).variance ψ :=
  variance_le_of_explained (forgetting_pos j D).le
    (fun _ base S => explained_le (stable_fixing W) base F.orth F.apart S F.le F.radical F.dim F.two F.room F.deep) symm

/-- To forget one dimension of a space without a radical divides the variance by at least 15. -/
theorem Extends.variance_le (ext : Extends (W ⊔ U) w) (orth : U ≤ W.dual) (apart : Disjoint W U) (flat : hull U = ⊥)
    (large : 9 ≤ room (W ⊔ U)) (symm : ∀ g s, Fixes W g → Fixes W s → s • (U ⊔ line w) = U ⊔ line w → ψ (g * s) = ψ g) :
    ((fixing W).variance fun g => (fixing (W ⊔ U)).ex fun k => ψ (g * k)) ≤ 0.066 * (fixing W).variance ψ :=
  variance_le_of_explained (by norm_num) (fun f base S => by
    have : 0 ≤ explained (fixing W) W f U := Law.variance_nonneg ..
    linarith [(explained_le_increment (e := 0) (stable_fixing W) base orth apart S ext (by omega) (by omega)).1 (.inr flat)]) symm

theorem covariance_sq_le_variance (small : ∀ g s, Fixes W g → Fixes (W ⊔ U) s → φ (g * s) = φ g) {v : ℝ}
    (bound : ((fixing W).variance fun g => (fixing (W ⊔ U)).ex fun k => ψ (g * k)) ≤ v) :
    (fixing W).covariance φ ψ ^ 2 ≤ (fixing W).variance φ * v := by
  have key (φ : Isom p I → ℝ) (small : ∀ g s, Fixes W g → Fixes (W ⊔ U) s → φ (g * s) = φ g) :
      ((fixing W).ex fun g => φ g * (fixing (W ⊔ U)).ex fun k => ψ (g * k)) = (fixing W).ex fun g => φ g * ψ g := by
    simp only [← Law.ex_const_mul]
    refine (Law.ex_comm ..).trans ((fixing_congr fun k b => ?_).trans (Law.ex_const _ _))
    rw [← fixing_right (b.mono le_sup_left) fun g => φ g * ψ g]
    exact fixing_congr fun g a => by rw [small g k a b]
  have mean := key (fun _ => 1) fun _ _ _ _ => rfl
  simp only [one_mul] at mean
  rw [Law.covariance_eq, ← key φ small, ← mean, ← Law.covariance_eq]
  exact (Law.covariance_sq_le ..).trans (mul_le_mul_of_nonneg_left bound (Law.variance_nonneg ..))

/-- The theorem as a bound on the correlation, which can be read in either direction. -/
theorem Forgets.covariance_sq_le (F : Forgets W U U' j D) (small : ∀ g s, Fixes W g → Fixes (W ⊔ U) s → φ (g * s) = φ g)
    (symm : ∀ g s, Fixes W g → Fixes W s → s • U' = U' → ψ (g * s) = ψ g) :
    (fixing W).covariance φ ψ ^ 2 ≤ (fixing W).variance φ * (forgetting p j D * (fixing W).variance ψ) :=
  covariance_sq_le_variance small (F.variance_le symm)

end EKEX.Geometry
