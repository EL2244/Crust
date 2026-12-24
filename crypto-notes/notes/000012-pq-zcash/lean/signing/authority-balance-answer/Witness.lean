import CyclotomicRingCover
/-! The counts at the page's ring, field and ranks; honest openings; and three variants in which the tags bind nothing. -/
open Finset Module
namespace TagBindingRing
open OneWordPerRow TagBindingCount Polynomial

theorem pratt (p a : ℕ) (l : List ℕ) (e : l.prod = p - 1) (h : ∀ q ∈ l, q.Prime) (u : (a : ZMod p) ^ (p - 1) = 1)
    (v : ∀ q ∈ l, (a : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime :=
  lucas_primality p a u fun q k d => by
    obtain ⟨s, m, t⟩ := (Prime.dvd_prod_iff k.prime).1 (e ▸ d)
    rw [(Nat.prime_dvd_prime_iff_eq k (h s m)).1 t]; exact v s m
/-- the order of the field of words, the norm of g = 1 + X + X^31 - X^32 - X^64 in ℤ[X]/(X^128 + 1) -/
abbrev N : ℕ := 379354860480536376940504058476946330353153
private theorem prime0 : Nat.Prime 1844175901 := pratt 1844175901 2 [2, 2, 3, 5, 5, 7, 41, 21419] (by norm_num)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
private theorem prime1 : Nat.Prime 78871714933969 := pratt 78871714933969 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 11, 1844175901] (by norm_num)
  (by simp only [List.forall_mem_cons, prime0, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
private theorem prime2 : Nat.Prime 176110491979787338689091 := pratt 176110491979787338689091 10 [2, 3, 5, 43, 71, 24379, 78871714933969] (by norm_num)
  (by simp only [List.forall_mem_cons, prime1, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
private theorem prime3 : Nat.Prime 189847110354210751106840099 := pratt 189847110354210751106840099 2 [2, 7, 7, 11, 176110491979787338689091] (by norm_num)
  (by simp only [List.forall_mem_cons, prime2, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
private theorem prime4 : Nat.Prime 933897751 := pratt 933897751 3 [2, 3, 5, 5, 5, 23, 54139] (by norm_num)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
theorem N_prime : Nat.Prime N := pratt 379354860480536376940504058476946330353153 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 199, 933897751, 189847110354210751106840099] (by norm_num)
  (by simp only [List.forall_mem_cons, prime3, prime4, List.not_mem_nil, false_imp_iff, implies_true]; norm_num) (by reduce_mod_char)
  (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; reduce_mod_char; decide)
instance : Fact N.Prime := ⟨N_prime⟩

section
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)
theorem aeval_onto : Function.Surjective (aeval (R := ℤ) (xR P)) := fun ⟨y, h⟩ => by
  simp only [Neg.R, Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, Subtype.ext (aeval_algHom_apply P.R.val (xR P) p).symm⟩
/-- the ring map that sends X to a root ρ of X^d + 1 -/
noncomputable def atRoot {F : Type*} [CommRing F] (ρ : F) (h : ρ ^ d = -1) : P.R →+* F :=
  (aeval (R := ℤ) (xR P)).toRingHom.liftOfSurjective (aeval_onto P) ⟨(aeval (R := ℤ) ρ).toRingHom, fun p m => by
    obtain ⟨s, rfl⟩ := ker P p ((aeval_algHom_apply P.R.val (xR P) p).trans (congrArg Subtype.val (show aeval (xR P) p = 0 from m)))
    simp [RingHom.mem_ker, h]⟩
theorem atRoot_X {F : Type*} [CommRing F] (ρ : F) (h : ρ ^ d = -1) : atRoot P ρ h (xR P) = ρ := by
  refine (congrArg _ (aeval_X (R := ℤ) (xR P)).symm).trans ((RingHom.liftOfSurjective_comp_apply (f := (aeval (R := ℤ) (xR P)).toRingHom) _ _ X).trans ?_)
  simp
theorem nrm_one : P.nrm 1 = 1 := by
  have e : (1 : K) = P.b 0 := by rw [P.hb]; simp
  rw [Neg.nrm, e, Basis.repr_self, sum_eq_single 0] <;> simp +contextual [Finsupp.single_apply, eq_comm]
end

/-- The page's quotient map φ: it sends g to 0, and its values fill the field of order N. -/
noncomputable def word : (std 128).R →+* ZMod N := atRoot _ 219991858305903445940123170280960400242768 (by reduce_mod_char)
theorem word_g : let x := xR (std 128); word (1 + x + x ^ 31 - x ^ 32 - x ^ 64) = 0 ∧ Function.Surjective word :=
  ⟨by simp only [word, map_sub, map_add, map_pow, map_one, atRoot_X]; reduce_mod_char, ZMod.ringHom_surjective _⟩

open Classical in
/-- Lemma 2(a) for d = 128, the page's φ, five tags on rows 1 to 5, and n + (M + 6) = 24 as in all six sets. The sets Cs and Lb exist (Cs_exists, Lb_exists). -/
theorem bad_challenge_page {n M : ℕ} (e : n + (M + 6) = 24) (sz sf a u tau B o v w) (Cs : Finset (std 128).R) (hC : ∀ c, c ∈ Cs ↔ (std 128).nrm c ≤ tau) (Lb : Finset _)
    (hL : ∀ z f, (∀ l, ∑ k, a l k * (z k : AdjoinRoot _) + f l ∈ (std 128).R) → star (n := Fin n) (M := Fin (M + 6)) (std 128) sz sf z f ≤ Real.sqrt 2 * B → (z, f) ∈ Lb) :
    (#{x : Fin 5 → ZMod N | BadR (std 128) sz sf word a u tau B 0 (fun l : Fin 5 => ⟨l + 1, by omega⟩) o v w x} : ℝ) / Fintype.card (Fin 5 → ZMod N) ≤ Cs.card * 3073 / 256 * Lb.card / N ^ 5 := by
  have h := bad_challenge_count_ring (std 128) sz sf word a u tau B 0 (fun l : Fin 5 => ⟨l + 1, by omega⟩) o v w 7 rfl Cs hC Lb hL
  rw [Fintype.card_fin, Fintype.card_fin, e] at h
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := (Nat.cast_le (α := ℝ)).2 h
  push_cast at this
  convert ((le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).2 this).trans_eq (show _ = (Cs.card : ℝ) * 3073 / 256 * Lb.card by ring)

variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K) {n M F τ : Type*} [Fintype n] [Fintype M] [Field F]
  (sz : Set.Ioi (0:ℝ)) (sf : M → Set.Ioi (0:ℝ)) (φ : P.R →+* F) (a : M → n → K) {tau B : ℝ} (r0 : M) (r : τ → M)
  {z : n → P.R} {f : M → K} (I : M → P.R) (t : 1 ≤ tau) (s : star P sz sf z f ≤ B)
/-- the key with secret z, noise f and integer parts I -/
def key (z : n → P.R) (f : M → K) (I : M → P.R) (l : M) : K := ∑ k, a l k * (z k : K) + f l - I l
include t s
/-- A key made from a short secret has an opening, for any matrix. -/
theorem key_opens : Op P sz sf φ a (key P a z f I) tau B 1 z f I :=
  ⟨(nrm_one P).le.trans t, by simp, s, fun l => by simp [Row, key]⟩
/-- With the true offset and words, that opening meets the tags for every challenge and claims the committed value. -/
theorem honest_meets (v : F) (x : τ → F) : let o := v + φ (I r0)
    Tags P φ r0 r o v (fun l => -φ (I (r l))) 1 I x ∧ -φ (I r0) + φ 1 * o = φ 1 * v := ⟨fun l => by simp, by simp⟩
/-- With a false offset, some challenge is bad whatever words are committed: the count is not zero. -/
theorem false_offset_bad {o v : F} (h : o ≠ v + φ (I r0)) (w : τ → F) : ∃ x, BadR P sz sf φ a (key P a z f I) tau B r0 r o v w x := by
  have m : -φ (I r0) + φ 1 * o - φ 1 * v ≠ 0 := fun e => h (by rw [map_one] at e; linear_combination e)
  refine ⟨fun l => (w l + φ (I (r l))) / (-φ (I r0) + φ 1 * o - φ 1 * v), 1, z, f, I, key_opens P sz sf φ a I t s, fun l => ?_, m⟩
  have := div_mul_cancel₀ (w l + φ (I (r l))) m
  rw [map_one] at *; linear_combination this
/-- Broken variant: with no tags, a false offset always passes. -/
theorem no_tags [IsEmpty τ] {o v : F} (h : o ≠ v + φ (I r0)) (w x : τ → F) : BadR P sz sf φ a (key P a z f I) tau B r0 r o v w x :=
  have ⟨y, b⟩ := false_offset_bad P sz sf φ a r0 r I t s h w; Subsingleton.elim y x ▸ b
/-- Broken variant: if the challenge is known before the words are committed, a false offset always passes. -/
theorem challenge_first {o v : F} (h : o ≠ v + φ (I r0)) (x : τ → F) : ∃ w, BadR P sz sf φ a (key P a z f I) tau B r0 r o v w x :=
  ⟨fun l => -φ (I (r l)) + x l * (-φ (I r0) + o - v), 1, z, f, I, key_opens P sz sf φ a I t s, fun l => by rw [map_one]; ring,
    fun e => h (by rw [map_one] at e; linear_combination e)⟩
omit t s in
theorem coeff_le {z : n → P.R} {f : M → K} {ρ : ℝ} (h : star P sz sf z f ≤ ρ) (j i) : |P.b.repr (pack P sz sf z f j) i| ≤ ρ * wid (n := n) sz sf j := by
  rw [← norm_pack, norm_eq] at h
  have p : (0:ℝ) < wid (n := n) sz sf j := (wid (n := n) sz sf j).2
  refine (Real.abs_le_sqrt (single_le_sum (f := fun i => P.b.repr (pack P sz sf z f j) i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))).trans ((div_le_iff₀ p).1 ((le_abs_self _).trans ((Real.abs_le_sqrt ?_).trans h)))
  rw [div_pow]
  exact single_le_sum (f := fun j => P.nrm (pack P sz sf z f j) ^ 2 / (wid (n := n) sz sf j : ℝ) ^ 2) (fun _ _ => by positivity) (mem_univ j)
omit t s in
/-- Sparseness can hold: give each entry of the secret two rows, which read it in base Q. -/
theorem sparse_instance [DecidableEq M] (e : n × Bool ↪ M) (Q : ℕ) (q : 0 < Q) {ρ : ℝ} (h1 : ρ * sz < Q ^ 2) (h2 : ∀ l, ρ * sf l * Q < 1) (z : n → P.R) (f : M → K) (I : M → P.R)
    (h : ∀ l, ∑ k, (if l = e (k, false) then algebraMap ℝ K (1 / Q) else if l = e (k, true) then algebraMap ℝ K (1 / Q ^ 2) else 0) * (z k : K) + f l = I l) (s : star P sz sf z f ≤ ρ) : z = 0 ∧ f = 0 := by
  classical
  have q0 : (0:ℝ) < Q := by exact_mod_cast q
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast q
  have cf : ∀ l i, |P.b.repr (f l) i| * Q < 1 := fun l i => (mul_le_mul_of_nonneg_right (coeff_le P sz sf s (.inr l) i) q0.le).trans_lt (h2 l)
  have dig : ∀ (x m : ℤ) (y : ℝ), x / (Q:ℝ) + y = m → |y| * Q < 1 → x = Q * m := fun x m y a b => by
    have : ((x - Q * m : ℤ) : ℝ) = -(y * Q) := by push_cast; rw [← a]; field_simp; ring
    have : |x - Q * m| < 1 := by rw [← Int.cast_lt (R := ℝ), Int.cast_abs, this, abs_neg, abs_mul, abs_of_pos q0]; simpa using b
    have := Int.abs_lt_one_iff.1 this; omega
  have z0 : z = 0 := funext fun k => Subtype.ext (P.b.repr.injective (Finsupp.ext fun i => by
    have row : ∀ (b : Bool) (c : ℝ), (∀ j, (if e (k, b) = e (j, false) then algebraMap ℝ K (1 / Q) else if e (k, b) = e (j, true) then algebraMap ℝ K (1 / Q ^ 2) else 0) = if j = k then algebraMap ℝ K c else 0) →
        ∃ m : ℤ, c * P.b.repr (z k) i + P.b.repr (f (e (k, b))) i = m := fun b c u => by
      obtain ⟨m, hm⟩ := int_coeff P _ (I (e (k, b))).2 i
      refine ⟨m, ?_⟩; rw [← hm, ← h]; simp only [u]; simp [← Algebra.smul_def]
    obtain ⟨x, hx⟩ := int_coeff P _ (z k).2 i
    obtain ⟨m, a⟩ := row false (1 / Q) fun j => by simp [eq_comm]
    obtain ⟨m', b⟩ := row true (1 / Q ^ 2) fun j => by simp [eq_comm]
    have c := (coeff_le P sz sf s (.inl k) i).trans_lt h1
    change |P.b.repr (z k) i| < _ at c
    rw [hx] at a b c
    obtain rfl := dig x m _ (by rw [← a]; ring) (cf _ i)
    obtain rfl := dig m m' _ (by rw [← b]; push_cast; field_simp) (cf _ i)
    have : |m'| < 1 := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_abs]; push_cast at c ⊢; rw [abs_mul, abs_mul, abs_of_pos q0] at c; nlinarith [abs_nonneg (m' : ℝ), mul_pos q0 q0]
    simp [hx, Int.abs_lt_one_iff.1 this]))
  refine ⟨z0, funext fun l => small_zero P _ ?_ fun i => ?_⟩
  · have := h l; simp only [z0, Pi.zero_apply, ZeroMemClass.coe_zero, mul_zero, sum_const_zero, zero_add] at this; exact this ▸ (I l).2
  · nlinarith [cf l i, abs_nonneg (P.b.repr (f l) i)]
omit t s in
/-- Q = 500 serves for the widths of all six sets and B' = rk(16) 57.09, so 10 rows carry a secret of rank 5. -/
theorem sparse_widths (a : (sz : ℝ) ≤ 453.7) (b : ∀ l, (sf l : ℝ) ≤ 11.4444 / 10 ^ 6) : let ρ := Real.sqrt 2 * (Real.sqrt (32 / 15) * 57.09)
    ρ * sz < (500 : ℕ) ^ 2 ∧ ∀ l, ρ * sf l * (500 : ℕ) < 1 := by
  intro ρ
  have h : ρ ≤ 118 := by
    have : Real.sqrt 2 * Real.sqrt (32 / 15) ≤ 2.066 := by rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.2 (by norm_num)
    simp only [ρ]; rw [← mul_assoc]; linarith
  have z : (0:ℝ) < sz := sz.2
  refine ⟨by push_cast; nlinarith, fun l => ?_⟩
  have := b l; have : (0:ℝ) < sf l := (sf l).2
  push_cast; nlinarith
omit s in
/-- Broken variant: without sparseness the second count fails. Under the zero matrix no challenge is bad, and the openings outnumber the bound. -/
theorem sparse_needed [Nonempty n] (Cs : Finset P.R) (v : F) : ∃ (sf : M → Set.Ioi (0:ℝ)) (B : ℝ) (S : Finset (P.R × (n → P.R) × (M → K))),
    (∀ x, ¬ BadR P sz sf φ (0 : M → n → K) 0 tau B r0 r v v 0 x) ∧
    (∀ x, ∀ s ∈ S, ∃ I, Op P sz sf φ 0 0 tau B s.1 s.2.1 s.2.2 I ∧ Tags P φ r0 r v v 0 s.1 I x) ∧
    (∀ s ∈ S, ∀ s' ∈ S, ∀ i j : ℕ, xR P ^ i • s = xR P ^ j • s' → s = s') ∧
    ((Fintype.card n + Fintype.card M) * d + 1) * Cs.card < S.card * (2 * d) := by
  classical
  generalize ((Fintype.card n + Fintype.card M) * d + 1) * Cs.card = m
  let g : ℕ → ℝ := fun j => Real.sqrt (∑ _ : n, P.nrm (j : P.R) ^ 2 / (sz : ℝ) ^ 2)
  have g0 : ∀ j, 0 ≤ g j := fun _ => Real.sqrt_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j ∈ range (m + 1), g j := ⟨_, rfl⟩
  have B0 : 0 ≤ B := hB ▸ sum_nonneg fun j _ => g0 j
  have nt : Nontrivial K := nontrivial_of_ne _ _ (P.b.ne_zero 0)
  have cz : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  refine ⟨fun _ => ⟨1 / (B + 1), by show (0:ℝ) < _; positivity⟩, B, (range (m + 1)).image fun j : ℕ => (1, fun _ => (j : P.R), 0), ?_, ?_, ?_, ?_⟩
  · rintro x ⟨c, z, f, I, ⟨-, -, h, e⟩, -, u⟩
    have i : (I r0 : K) = f r0 := by have := e r0; simp only [Row, Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, zero_add] at this; exact (sub_eq_zero.1 this.symm).symm
    have b : P.nrm (f r0) / (1 / (B + 1)) ≤ B := (le_abs_self _).trans ((Real.abs_le_sqrt (by
      rw [div_pow]; exact (single_le_sum (f := fun l => P.nrm (f l) ^ 2 / (1 / (B + 1)) ^ 2) (fun _ _ => by positivity) (mem_univ r0)).trans (le_add_of_nonneg_left (by positivity)))).trans h)
    have z0 : (I r0 : K) = 0 := small_zero P _ (I r0).2 fun k => by
      have : |P.b.repr (f r0) k| ≤ P.nrm (f r0) := Real.abs_le_sqrt (single_le_sum (f := fun i => P.b.repr (f r0) i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))
      rw [one_div, div_inv_eq_mul] at b; rw [i]; nlinarith [abs_nonneg (P.b.repr (f r0) k)]
    exact u (by rw [show I r0 = 0 from Subtype.ext z0]; simp)
  · intro x s h
    obtain ⟨j, l, rfl⟩ := mem_image.1 h
    refine ⟨0, ⟨(nrm_one P).le.trans t, by simp, ?_, fun l => by simp [Row]⟩, fun l => by simp⟩
    exact le_trans (le_of_eq (by simp [star, g, Neg.nrm])) (hB ▸ single_le_sum (f := g) (fun j _ => g0 j) l)
  · intro s h s' h' i j e
    obtain ⟨k, -, rfl⟩ := mem_image.1 h; obtain ⟨k', -, rfl⟩ := mem_image.1 h'
    have e1 : xR P ^ i * 1 = xR P ^ j * 1 := congrArg Prod.fst e
    have e2 : xR P ^ i * k = xR P ^ j * k' := congrFun (congrArg (·.2.1) e) (Classical.arbitrary n)
    have un : IsUnit (xR P) := (isUnit_pow_iff (NeZero.ne d)).1 (by rw [show xR P ^ d = -1 from Subtype.ext P.hX]; exact isUnit_one.neg)
    rw [mul_one, mul_one] at e1; rw [e1] at e2; rw [(un.pow j).mul_left_cancel e2]
  · rw [card_image_of_injective _ fun k k' e => Nat.cast_injective (R := K) (congrArg Subtype.val (congrFun (congrArg (·.2.1) e) (Classical.arbitrary n))), card_range]
    exact (Nat.lt_succ_self m).trans_le (Nat.le_mul_of_pos_right _ (by have := NeZero.pos d; omega))
end TagBindingRing
#print axioms TagBindingRing.sparse_instance
#print axioms TagBindingRing.sparse_widths
#print axioms TagBindingRing.sparse_needed
#print axioms TagBindingRing.word_g
#print axioms TagBindingRing.bad_challenge_page
#print axioms TagBindingRing.honest_meets
#print axioms TagBindingRing.false_offset_bad
#print axioms TagBindingRing.no_tags
#print axioms TagBindingRing.challenge_first
