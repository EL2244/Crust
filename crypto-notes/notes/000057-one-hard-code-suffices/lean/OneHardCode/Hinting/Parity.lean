import OneHardCode.Hinting.HiddenIndex
import OneHardCode.Hinting.SumOfBits
import OneHardCode.Hinting.Nesting
import OneHardCode.Hinting.Powers

/-!
# The parity of the number of solutions becomes a bit of the hidden key

Extend a formula to a polynomial over a field, and sum it over one block of its variables at a time, as in the sum-check protocol.
By the two tools, each bit of such a sum becomes a hidden bit at the price of a few values of the sum before it (`sumsAreCheap`,
the paper's Lemma 13.14). Those values are revealed by induction. So a block multiplies the size only by a power of the number of
queries, which is far below the number of its summands.

The paper writes down one polynomial, for the syndrome equations. Here the polynomial extends an arbitrary formula.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 𝔽 Var J V L : Type} [Fintype 𝒦] [Field 𝔽] [Fintype 𝔽] [Algebra F2 𝔽] [Fintype Var] [Fintype J]
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] [Finite L] {P : (Var → 𝔽) → 𝔽} {c d n w z : ℕ} {ε : ℝ}

/-- Each bit of a sum of translates of a polynomial can be made a hidden bit, at the price of `w` values of the polynomial. -/
def SumsAreCheap (𝔽 Var J V L : Type) [Field 𝔽] [Fintype J] [AddCommGroup V] [AddCommGroup L] [Module F2 L] (d w z : ℕ) (ε : ℝ) :
    Prop :=
  ∀ P : (Var → 𝔽) → 𝔽, Poly d P → ∀ (e : J → Var → 𝔽) (φ : 𝔽 →+ F2), Asks V L P (fun y => φ (∑ j, P (y + e j))) w z ε

/-- **The two tools together.** The number `w` of queries does not depend on the length of the sum. -/
theorem Setting.sumsAreCheap {Row M : Type} [AddCommGroup Row] [Module F2 Row] [Fintype Row] [AddCommGroup M] [Module F2 M]
    [Finite M] {i k : ℕ} [Nontrivial (Fin k → Row)] (h : Setting 𝒦 𝔽 Var c ε) (large : 2 ^ i ≤ card 𝔽)
    {read : (Fin k × Fin k → M) × (Fin k → Row) → Fin (dim (Fin k → Row)) → 𝒦 → F2} (family : SumFamily Row J M _ read ε)
    (reads : Ands read n) (hk : k ≤ n) (rows : card Row ≤ n) (hM : dim M ≤ n) (hV : dim V ≤ n) (hL : dim L ≤ n) (hc : c ≤ n)
    (lock : c ^ (12 * i) ≤ n) (grid : dim (Fin k → Row) ≤ n) (width : dim (Fin k → Row) + k * k * (c ^ (12 * i) + 1) < w) :
    SumsAreCheap 𝔽 Var J V L (2 ^ i - 1) w (n ^ 30) ε := fun P poly e φ => by
  classical
  have two : 2 ≤ n := by have := h.large; omega
  -- The first tool delivers one of two messages, according to the summand with a hidden index.
  obtain ⟨T, U, X, Q, D, point, dummy, sized, few, linear, secure⟩ :=
    h.lock (V := M × V) (L := L) (m := n + n) φ (by omega) (by omega) (by simp; omega) large
  obtain ⟨sim, valid, hides⟩ :=
    secure (fun y j => P (y + j)) poly.translate fun y => (poly.translate y).congr fun _ => by rw [add_comm]
  have valid (y) := always_bind (μ := unif F2) fun β _ r mem =>
    (either_valid (side := fun u q => P ((point (y, u) q).1 + (point (y, u) q).2)) (valid y) dummy β r mem).1
  have entries : card X ≤ n := sized.oneSided.trans lock
  obtain ⟨hU, hX, hT, gates⟩ := sized.either
  -- The second tool encrypts under a claim about the whole sum.
  obtain ⟨B, ⟨G⟩⟩ := h.garbling (Fin k → Row) ((Place Row k → V × (X → L)) × V) grid (z := n ^ 7)
    (by simp only [dim_prod, dim_fun, card_prod, card_fin]; powers two) (by omega) (by positivity)
  obtain ⟨dummy', encrypts⟩ := family.encryptsIf G (β := fun y j => φ (P (y + e j))) (fun y r mem => (valid y r mem).linear)
    fun j => (hides (e j)).twoOutcomes
  -- Its hidden key consists of the grid and of `k²` keys of the first tool.
  have count {x} (le : x ≤ c ^ (12 * i) + 1) := Nat.mul_le_mul_left (k * k) le
  have sized : Sized (SumFamily.decrypt G read (eitherDecrypt D)) (w - 1) (n ^ 25) := by
    have := G.short
    refine ⟨?_, ?_, ?_, (SumFamily.ands_decrypt G gates reads rows).mono ?_⟩
    · have := count hU
      rw [dim_prod, dim_fun (X := F2 × U), card_prod, card_fin]
      omega
    · have := count hX
      simp only [card_prod, card_fin]
      omega
    · rw [dim_prod, dim_fun, card_prod, card_prod, card_fin]
      exact (show _ ≤ k * k * card Row * (3 * (c ^ (12 * i) * (n + n))) + 4 * n * (c * n ^ 7) by gcongr).trans (by powers two)
    · rw [dim_prod, dim_fun (X := L)]
      exact (show _ ≤ _ + (_ + k * k * (n * n * (3 * (c ^ (12 * i) * (n + n)) + 1))) from
        Nat.add_le_add_left (Nat.add_le_add_left (by gcongr) _) _).trans (by powers two)
  -- Encrypt under both claims. The true one is the hidden bit.
  refine ⟨_, _, _, (Fin k × Fin k) × Q, _, fun p q => (point (p.1, (p.2.2.2 q.1).2) q.2).1 + (point (p.1, (p.2.2.2 q.1).2) q.2).2,
    fun u => u.1, _, sized.either.mono (by omega) (by powers two), ?_, by affine, by affine, fun y => ?_,
    fun f Y hf => (encrypts.either f Y hf).mono ?_⟩
  · have := count (few.trans (Nat.le_succ _))
    simp only [card_prod, card_fin]
    omega
  · rw [map_sum]
    exact either_valid (side := fun (u : _ × (Fin k × Fin k → F2 × U)) (q : _ × Q) =>
      P ((point (y, (u.2 q.1).2) q.2).1 + (point (y, (u.2 q.1).2) q.2).2))
      (family.simulate_valid G (side := fun (u : F2 × U) q => P ((point (y, u.2) q).1 + (point (y, u.2) q).2)) (valid y)) _ _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2
      (show 4 * (k * k * card Row * (c ^ (12 * i) * (n + n))) + 2 + 12 * (n * n ^ 7) ≤ n ^ 30 by powers two)) h.nonneg)
    simp only [card_prod, card_fin]
    push_cast
    linarith

/-- The sum over `n` blocks of variables. -/
def sumOver (P : (Var → 𝔽) → 𝔽) (e : Fin n → J → Var → 𝔽) (y : Var → 𝔽) : 𝔽 := ∑ j : Fin n → J, P (y + ∑ i, e i (j i))

omit [Fintype 𝔽] [Algebra F2 𝔽] [Fintype Var] in
theorem sumOver_succ (e : Fin (n + 1) → J → Var → 𝔽) (y : Var → 𝔽) :
    sumOver P e y = ∑ j, sumOver P (fun i => e i.succ) (y + e 0 j) := by
  rw [sumOver, ← (Fin.consEquiv fun _ => J).sum_comp, Fintype.sum_prod_type]
  simp [sumOver, Fin.sum_univ_succ, Fin.consEquiv, add_assoc]

section
variable (tools : Tools 𝒦 c ε) (cheap : SumsAreCheap 𝔽 Var J (Fin c → 𝒦 → F2) L d c z ε) (hV : dim V ≤ z) (pos : 0 < z)
include tools cheap hV pos

/-- **One more block.** If a polynomial is revealed, so is each bit of a long sum of its translates. -/
theorem Reveals.bit_of_sum {a : ℕ} (ha : 0 < a) (poly : Poly d P) (h : Reveals V L P (a * z) a (a * z) ε) (e : J → Var → 𝔽)
    (φ : 𝔽 →+ F2) : Reveals V L (fun y => φ (∑ j, P (y + e j))) 0 (c ^ 6 * a) (c ^ 6 * a * z) ε := by
  have hc : 0 < c := by have := tools.large; omega
  have grows : z ≤ c * (c * (a * z)) := (Nat.le_mul_of_pos_left z (show 0 < c * c * a by positivity)).trans_eq (by ring)
  refine (((cheap P poly e φ).mono tools.nonneg grows le_rfl).answer tools
    (fun Q _ few => .pi tools few (fun q => h.map (fun y : Q → Var → 𝔽 => y q) fun x => x) (hV.trans (Nat.le_mul_of_pos_left z ha)))
    (by omega) (by omega)).mono tools.nonneg le_rfl ?_ (le_of_eq (by ring))
  have := room tools.large a
  have := Nat.le_mul_of_pos_right c ha
  have := Nat.mul_le_mul_right a (Nat.pow_le_pow_right hc (show 3 ≤ 6 by decide))
  omega

/-- The sum of an easy polynomial over `n` blocks is revealed. -/
theorem reveals_sumOver (bits : dim 𝔽 ≤ c) (point : dim (Var → 𝔽) ≤ c) (poly : Poly d P) (easy : Ands P z)
    (e : Fin n → J → Var → 𝔽) :
    Reveals V L (sumOver P e) (c ^ (8 * n + 1) * z) (c ^ (8 * n + 1)) (c ^ (8 * n + 1) * z) ε := by
  have hc : 0 < c := by have := tools.large; omega
  induction n with
  | zero =>
    have grows : z ≤ c ^ (8 * 0 + 1) * z := Nat.le_mul_of_pos_left z (by positivity)
    exact .of_ands ((easy.congr (by simp [sumOver])).mono grows) tools.nonneg
      (by simpa only [mul_zero, zero_add, pow_one]) (by omega)
  | succ n ih =>
    have bit (i : Fin (dim 𝔽)) := ((ih fun i => e i.succ).bit_of_sum tools cheap hV pos (by positivity)
      (.sum _ fun _ => poly.translate _) (e 0) (.mk' (coords 𝔽 · i) (by simp))).mono
      tools.nonneg (Nat.zero_le (c ^ 6 * c ^ (8 * n + 1) * z)) le_rfl le_rfl
    refine (((Reveals.pi tools (by simpa using bits) bit (hV.trans (Nat.le_mul_of_pos_left z (by positivity)))).map (fun y => y)
      fun x => (coords 𝔽).symm x).congr fun y => (sumOver_succ e y).trans ((coords 𝔽).symm_apply_apply _).symm).mono tools.nonneg
      (le_of_eq (by ring)) ((Nat.le_mul_of_pos_left _ hc).trans_eq (by ring)) (le_of_eq (by ring))

end

/-- A formula extends to a polynomial with a small circuit. -/
theorem exists_extension {f : (Var → F2) → F2} (h : Formula f n) : ∃ P : (Var → 𝔽) → 𝔽,
    Poly n P ∧ (∃ k < n, Ands P (k * (dim 𝔽 * dim 𝔽))) ∧ ∀ x, (P fun i => algebraMap F2 𝔽 (x i)) = algebraMap F2 𝔽 (f x) := by
  classical
  induction h with
  | leaf h =>
    obtain ⟨ℓ, c, h⟩ := h
    refine ⟨fun y => ∑ i, y i * algebraMap F2 𝔽 (ℓ (Pi.single i 1)) + algebraMap F2 𝔽 c,
      .add (.sum _ fun i => (Deg.var i).mul (.const (d := 0) _)) (.const _), ⟨0, one_pos, .of_affine (by affine)⟩, fun x => ?_⟩
    conv_rhs => rw [h, pi_eq_sum_univ' x]
    simp only [map_add, map_sum, ZMod.map_smul, smul_eq_mul, map_mul]
  | add _ _ ih ih' =>
    obtain ⟨P, poly, ⟨k, _, ands⟩, eq⟩ := ih
    obtain ⟨P', poly', ⟨k', _, ands'⟩, eq'⟩ := ih'
    exact ⟨_, (poly.mono (by omega)).add (poly'.mono (by omega)), ⟨k + k', by omega, (ands.add ands').mono (le_of_eq (by ring))⟩,
      by simp [eq, eq']⟩
  | mul _ _ ih ih' =>
    obtain ⟨P, poly, ⟨k, _, ands⟩, eq⟩ := ih
    obtain ⟨P', poly', ⟨k', _, ands'⟩, eq'⟩ := ih'
    exact ⟨_, poly.mul poly', ⟨k + k' + 1, by omega, (ands.map₂ ands' (· * ·)).mono (le_of_eq (by ring))⟩, by simp [eq, eq']⟩
  | mono _ le ih =>
    obtain ⟨P, poly, ⟨k, _, ands⟩, eq⟩ := ih
    exact ⟨P, poly.mono le, ⟨k, by omega, ands⟩, eq⟩

/-- **The parity of a formula is revealed.** -/
theorem reveals_parity {In : Type} [AddCommGroup In] [Module F2 In] [Finite In] [AddCommGroup J] [Module F2 J] (tools : Tools 𝒦 c ε)
    (cheap : SumsAreCheap 𝔽 Var J (Fin c → 𝒦 → F2) L d c z ε) (hV : dim V ≤ z) (bits : dim 𝔽 ≤ c) (point : dim (Var → 𝔽) ≤ c)
    (easy : d * (dim 𝔽 * dim 𝔽) < z) (fits : dim (In × (Fin (n + 1) → J)) ≤ card Var) {f : In × (Fin (n + 1) → J) → F2}
    (formula : Formula f d) : Reveals V L (fun y => ∑ j, f (y, j)) 0 (c ^ (8 * n + 7)) (c ^ (8 * n + 7) * z) ε := by
  classical
  have hc : 0 < c := by have := tools.large; omega
  obtain ⟨write, back, inverse⟩ := exists_retraction (A := In × (Fin (n + 1) → J)) (V := Var → F2) (fits.trans (by simp))
  obtain ⟨P, poly, ⟨k, lt, ands⟩, extend⟩ := exists_extension (𝔽 := 𝔽) (formula_pre formula fun x => back x)
  obtain ⟨φ, hφ⟩ := exists_section (algebraMap F2 𝔽).toAddMonoidHom
  let embed : In × (Fin (n + 1) → J) →+ (Var → 𝔽) :=
    .mk' (fun x i => algebraMap F2 𝔽 (write x i)) fun _ _ => funext fun _ => by simp
  let e (i : Fin (n + 1)) (j : J) := embed (0, fun i' => if i' = i then j else 0)
  -- Reveal the sum over all blocks but one, and then one bit of the whole sum.
  have inner := reveals_sumOver tools cheap hV (by omega) bits point poly
    (ands.mono ((Nat.mul_le_mul_right _ lt.le).trans easy.le)) fun i => e i.succ
  have last := (inner.bit_of_sum tools cheap hV (by omega) (by positivity) (.sum _ fun _ => poly.translate _) (e 0) φ).map
    (fun y : In => embed (y, 0)) fun x => x
  rw [show c ^ 6 * c ^ (8 * n + 1) = c ^ (8 * n + 7) by ring] at last
  -- At a Boolean point, this bit is the parity.
  refine last.congr fun y => Eq.trans ((algebraMap F2 𝔽).injective (hφ _)).symm (congrArg φ ?_)
  refine Eq.trans ?_ (sumOver_succ (P := P) e (embed (y, 0)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have split : embed (y, 0) + ∑ i, e i (j i) = embed (y, j) := by
    rw [← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (funext fun i => by simp [Prod.snd_sum, Finset.sum_apply]))
  rw [split]
  exact ((extend _).trans (by rw [inverse]; rfl)).symm

end OneHardCode.Hinting
