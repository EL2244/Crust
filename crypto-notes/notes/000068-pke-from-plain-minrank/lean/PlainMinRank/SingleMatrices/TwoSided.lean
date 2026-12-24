import PlainMinRank.SingleMatrices.Zones
import PlainMinRank.SingleMatrices.Anticommutation
import PlainMinRank.Generator.Program.Ingredients
import PlainMinRank.Rules.FamilyPads

/-!
# From one pseudorandom matrix to a pad on families (Lemmas 21.4 and 21.5, and Step 3 of Proposition 21.7)

The blow-up of a pad is a sum of terms that are the identity on some zone. Take one such sum for each member of a family. By
the anticommutation relation, every member is then `X a + a' X'` up to noise, with fixed `a` and `a'`, and with the same
nearly square `X` and `X'` for all members. Substituting pads for `X` and `X'` gives a common-support pad.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity Cryptography Matrix
open scoped Kronecker

variable {𝒟 : Tests} {ε ε' : ℝ} {Zone : Type} [Fintype Zone] {h l w K r θ : ℕ}

/-- **Lemma 21.4.** With its index bits rearranged, a sum of few Kronecker products is a sum over zones, up to low rank. -/
theorem ShortForm.zoneSum {act : Zone → Mat w w →+* Mat h h} {b s : ℕ} (few : 𝒟.ShortForm ε 1 1 K l h θ)
    (swap : IsZoneSum act r (Swap.exchange (Fin h))) (size : l = h * b) (rank : K * (r * b) + (θ + θ) ≤ s) :
    𝒟.PseudorandomIn ε {T : Matrix (Fin h × Fin l) _ F2 | IsZoneSum act s T} := by
  obtain ⟨Ω, μ, Γ, U, E, small, few⟩ := few
  have e : Fin l ≃ Fin h × Fin b := Fintype.equivOfCardEq (by simpa using size)
  let column (y : Fin h × Fin l) := (e.symm (y.1, (e y.2).2), (e y.2).1)
  have inverse (y) : (column (column y).swap).swap = y := by simp [column]
  refine ⟨_, (few.image (.mk' (fun T => (T 0 0).submatrix Prod.swap column) fun _ _ => rfl) fun T =>
    ⟨fun _ _ => T.submatrix Prod.swap fun y => (column y.swap).swap,
      Matrix.ext fun x y => congrArg (T x) (inverse y)⟩).near_unif, fun _ hT => ?_⟩
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hT
  change IsZoneSum act s ((∑ f, U ω 0 f ⊗ₖ Γ ω f 0 + E ω 0 0).submatrix Prod.swap column)
  convert IsZoneSum.sum_add (fun f => swap.kronecker e (U ω 0 f) (Γ ω f 0))
    (rank_le_of_mem_compression (submatrix_mem_compression (small ω 0) id Prod.swap column) 0) (by simpa using rank) using 1
  ext
  simp [Matrix.sum_apply, column]

/-- Equation (20.4). On the right, the factors that involve the `Y v` do not depend on `w`. -/
theorem eq_two_sided {R J ι : Type} [Ring R] [Fintype J] [DecidableEq J] [Fintype ι] {B A A' B' : J → ι → R} {Y : J → R}
    (relation : ∀ v w, ∑ ζ, (B v ζ * A w ζ + A' w ζ * B' v ζ) = if v = w then 1 else 0)
    (commutes : ∀ v w ζ, Commute (Y v) (A' w ζ)) (w : J) :
    Y w = ∑ ζ, ((∑ v, Y v * B v ζ) * A w ζ + A' w ζ * ∑ v, Y v * B' v ζ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← (commutes _ _ _).left_comm, mul_assoc, ← mul_add]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, relation]

/-- **Lemma 21.5.** Independent sums over zones, one for each member, form a two-sided family. -/
theorem twoSidedForm_of_zoneSum {d m q Z : ℕ} {act : Zone → Mat w w →+* Mat h h}
    (sums : 𝒟.PseudorandomIn ε {T : Matrix (Fin h × Fin l) _ F2 | IsZoneSum act r T}) (size : w = 2 ^ (d * m)) (pos : 0 < q)
    (le : q ≤ d) (large : 64 * d ≤ m * q) (terms : Fintype.card Zone * 2 ^ q ≤ Z) (rank : 2 ^ d * r ≤ θ) :
    𝒟.TwoSidedForm ((2 ^ d : ℕ) * ε) (2 ^ d) Z h l θ := by
  subst size
  obtain ⟨B, A, A', B', relation⟩ := Anticommutation.exists_square_relation pos le large
  have name : Fin (2 ^ d) ≃ Str d := Fintype.equivOfCardEq (by simp)
  have e : Fin Z ≃ Zone × Fin (2 ^ q) ⊕ Fin (Z - Fintype.card Zone * 2 ^ q) := Fintype.equivOfCardEq (by simp; omega)
  let fixed (A : Str d → Fin (2 ^ q) → Mat _ _) (j) (c : Zone × Fin (2 ^ q) ⊕ Fin (Z - Fintype.card Zone * 2 ^ q)) : Mat h h :=
    c.elim (fun c => act c.1 (A (name j) c.2)) 0
  refine ⟨fun j ζ => fixed A j (e ζ), fun j ζ => fixed A' j (e ζ),
    (((Mimics.iid sums (Fin (2 ^ d))).congr (unif_fun _ _).symm).mono (by rw [Fintype.card_fin])).weaken fun T hT => ?_⟩
  choose Y E commutes ranks eq using hT
  let φ (z : Zone) := (onFirstPart (.refl (Fin h × Fin l))).toRingHom.comp (act z)
  have φ_eq (z a) : act z a ⊗ₖ (1 : Mat l l) = φ z a := (onFirstPart_eq (.refl _) _).symm
  let secret (B : Str d → Fin (2 ^ q) → Mat _ _) (c : Zone × Fin (2 ^ q) ⊕ Fin (Z - Fintype.card Zone * 2 ^ q)) :=
    c.elim (fun c => ∑ v, Y v c.1 * φ c.1 (B (name v) c.2)) 0
  refine ⟨fun ζ => secret B (e ζ), fun ζ => secret B' (e ζ), E, mem_compression_of_rank_le ranks (by simpa using rank),
    fun j => ?_⟩
  rw [eq, e.sum_comp fun c => secret B c * fixed A j c ⊗ₖ (1 : Mat l l) + fixed A' j c ⊗ₖ (1 : Mat l l) * secret B' c,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [secret, fixed, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  simp only [φ_eq] at commutes ⊢
  refine congrArg (· + _) (Finset.sum_congr rfl fun z _ => ?_)
  refine eq_two_sided (Y := fun v => Y v z) (A := fun v ζ => φ z (A (name v) ζ)) (A' := fun v ζ => φ z (A' (name v) ζ))
    (fun v w => ?_) (fun v _ _ => commutes v z _) j
  simp only [← map_mul, ← map_add, ← map_sum, relation, name.injective.eq_iff, apply_ite (φ z), map_one, map_zero]

/-- The binary logarithm of `e` is at least `11 / 8`. -/
theorem two_pow_le_exp {j k : ℕ} (le : 8 * j ≤ 11 * k) : (2 : ℝ) ^ j ≤ Real.exp k := by
  have le : (8 * j : ℝ) ≤ 11 * k := by exact_mod_cast le
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]

/-- **Lemmas 21.4 and 21.5,** with the paper's numbers. Its `l` is `h + n`, and its `d / q` is `u`. -/
theorem ShortForm.twoSidedForm {k n d q u v : ℕ} (few : 𝒟.ShortForm ε 1 1 (2 ^ k) (2 ^ n) (2 ^ h) (2 ^ (n + h - (2 * d + 2))))
    (hd : d = q * u) (hk : k = q * v) (hh : h = 512 * k * u ^ 2) (two : 2 ≤ d) (long : 8 * d ≤ k) (zones : 4 * k ≤ 2 ^ q)
    (fits : h ≤ n) : 𝒟.TwoSidedForm ((2 ^ d : ℕ) * ε) (2 ^ d) (2 ^ (4 * q)) (2 ^ h) (2 ^ n) (2 ^ (h + n - d)) := by
  have hq : 0 < q := Nat.pos_of_mul_pos_right (show 0 < q * u by omega)
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < q * u by omega)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < q * v by omega)
  have wide : 512 * k ≤ h := hh ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have tail : (2 : ℝ) ^ (k + 2 * d + 2) ≤ Real.exp k := two_pow_le_exp (by omega)
  obtain ⟨Zone, _, act, count, swap⟩ := exchange_isZoneSum (H := Fin (2 ^ h)) (G := 4 * v) (β := 64 * u ^ 2)
    (r := 2 ^ (2 * h - (k + 2 * d + 1))) (by omega) hq (by rw [Fintype.card_fin, ← pow_mul, hh, hk]; congr 1; ring) (by
      rw [show ((4 * v : ℕ) : ℝ) * q / 4 = k by rw [hk]; push_cast; ring, Real.exp_neg, mul_right_comm,
        mul_inv_le_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left tail (by positivity))
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_succ']
      congr 1
      omega)
  refine twoSidedForm_of_zoneSum (m := 64 * u) (q := q) (few.zoneSum (b := 2 ^ (n - h)) (s := 2 ^ (h + n - 2 * d)) swap
    (by rw [← pow_add]; congr 1; omega) ?_) (by rw [← pow_mul, hd]; congr 1; ring) hq (hd ▸ Nat.le_mul_of_pos_right q hu)
    (by rw [hd]; linarith) ?_ (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  · rw [← pow_add, ← pow_add, show k + (2 * h - (k + 2 * d + 1) + (n - h)) = n + h - (2 * d + 2) + 1 by omega,
      show h + n - 2 * d = n + h - (2 * d + 2) + 2 by omega]
    exact le_of_eq (by ring)
  · have : 4 * v ≤ 2 ^ q := by have := Nat.le_mul_of_pos_left v hq; omega
    exact (Nat.mul_le_mul_right _ (count.trans (Nat.mul_le_mul_right _ this))).trans_eq (by ring)

/-- Cutting a noisy codeword into blocks of columns gives a family with a common column space. -/
theorem Pad.columnBlocks {n : ℕ} (pad : 𝒟.Pad ε K {E : Mat n n | E.rank ≤ r}) (J p : Type) [Fintype J] [Fintype p]
    (rows : Fintype.card p ≤ n) (columns : Fintype.card J * Fintype.card p ≤ n) :
    𝒟.Pad (V := J → Matrix p p F2) ε K (compression r 0) := by
  have single : 𝒟.Pad (V := Unit → Mat n n) ε K (compression r 0) := pad.image (.mk' (fun T _ => T) fun _ _ => rfl)
    (fun T => ⟨T (), rfl⟩) fun E hE => mem_compression_of_rank_le (fun _ => hE) (by simp)
  refine (single.reshape (p' := p) (m' := J × p) le_rfl (by simpa using rows) (by simpa using columns)).image
    (.mk' (fun T j => (T ()).submatrix id (j, ·)) fun _ _ => rfl) (fun T => ⟨fun _ => .of fun x y => T y.1 x y.2, rfl⟩) ?_
  rintro E ⟨L, R, Y, X, eq⟩
  exact ⟨L, fun j => (R ()).submatrix id (j, ·), 0, 0, fun j => congrArg (·.submatrix id (j, ·)) (eq ())⟩

/-- Two independent pads, side by side. -/
theorem Pad.beside {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] {noise noise' : Set V} (pad : 𝒟.Pad ε K noise)
    (pad' : 𝒟.Pad ε K noise') : 𝒟.Pad (ε + ε) (K + K) (noise ×ˢ noise') := by
  obtain ⟨Ω, μ, A, s, E, small, h⟩ := pad
  obtain ⟨Ω', μ', A', s', E', small', h'⟩ := pad'
  have both := Pseudorandom.pair (𝒟 := 𝒟) (μ := μ.prod μ') (σ := fun x => (A x.1, A' x.2))
    (Y := fun x => codeword (A x.1) (s x.1) + E x.1) (Z := fun x => codeword (A' x.2) (s' x.2) + E' x.2)
    (.fix_right fun ω' _ => h.given (σ' := fun ω => (A ω, A' ω')))
    (.fix_left fun ω _ => h'.given (σ' := fun ω' => ((A ω, A' ω'), codeword (A ω) (s ω) + E ω)))
  refine .of both (fun x => Sum.elim (fun k => (A x.1 k, 0)) fun k => (0, A' x.2 k)) (by simp) fun x _ =>
    ⟨(E x.1, E' x.2), ⟨small _, small' _⟩, Sum.elim (s x.1) (s' x.2), ?_⟩
  ext <;> simp [codeword, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum, add_add_cancel_right]

/-- **Step 3 of Proposition 21.7.** The matrices `X` and `X'` of a two-sided family can be made uniform, and then replaced by two
pads on single matrices. -/
theorem TwoSidedForm.familyPad {J Z n : ℕ} (form : 𝒟.TwoSidedForm ε J Z h l θ) (pad : 𝒟.Pad ε' K {E : Mat n n | E.rank ≤ r})
    (pos : 0 < Z) (fits : Z * (h * l) ≤ n) : 𝒟.FamilyPad (ε' + ε' + ε) (h * l) J (h * l) (K + K) (r + θ) (r + θ) := by
  obtain ⟨a, a', P, near, shape⟩ := form
  have wide := pad.columnBlocks (Fin Z) (Fin h × Fin l) (by simpa using (Nat.le_mul_of_pos_left _ pos).trans fits)
    (by simpa using fits)
  let V := Matrix (Fin h × Fin l) (Fin h × Fin l) F2
  let Λ : (Fin Z → V) × (Fin Z → V) →+ Fin J → V :=
    .mk' (fun X j => ∑ ζ, (X.1 ζ * a j ζ ⊗ₖ (1 : Mat l l) + a' j ζ ⊗ₖ (1 : Mat l l) * X.2 ζ)) fun _ _ => funext fun _ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; abel
  have (T : Fin J → V) : ∃ X, ∃ E ∈ compression θ θ, T ∈ P.support → Λ X + E = T := by
    by_cases hT : T ∈ P.support
    · obtain ⟨X, X', E, hE, eq⟩ := shape T hT
      exact ⟨(X, X'), E, hE, fun _ => (funext eq).symm⟩
    · exact ⟨0, 0, zero_mem_compression, fun m => (hT m).elim⟩
  choose X E small eq using this
  have uniform : 𝒟.Near ε ((P.prod (unif _)).map fun x => Λ x.2 + E x.1) (unif _) := by
    refine (near.process' (unif _) fun T U => Λ U + T).congr (P.bind_congr_support (g := fun T => law (Λ · + E T)) fun T hT => ?_)
      ((Law.bind_comm _ _ _).trans ((Law.bind_congr _ fun U => law_add_left (Λ U)).trans (Law.bind_const _ _)))
    exact Eq.trans (law_congr fun U => by rw [map_add, add_assoc, eq T hT]) (law_comp (law_add_right (X T)) (Λ · + E T))
  refine ((wide.beside wide.transpose).substitute (σ := fun _ => (0 : F2)) (fun _ => Λ) E (pseudorandom_unit_iff.2 uniform) ?_
    fun _ => .const _).reshape le_rfl (by simp) (by simp)
  rintro T - F ⟨⟨L, R, _, _, first⟩, _, _, Y, X, second⟩
  refine add_mem_compression ⟨L, fun j => ∑ ζ, R ζ * a j ζ ⊗ₖ (1 : Mat l l), fun j => ∑ ζ, a' j ζ ⊗ₖ (1 : Mat l l) * Y ζ, X,
    fun j => ?_⟩ (small T)
  have empty (P : Matrix (Fin h × Fin l) (Fin 0) F2) (Q : Matrix (Fin 0) (Fin h × Fin l) F2) : P * Q = 0 := by ext; rfl
  simp only [Λ, AddMonoidHom.mk'_apply, first, second, empty, add_zero, zero_add, Finset.sum_add_distrib, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc, V]

end PlainMinRank.Tests
