import NodeHiding.TrueValueSupport
import NodeHiding.Identity
/-! The typed prover and run_identity. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding.HidingResults
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F) (P : Circ F)
  {x : Fin 8 → K} {W : ℕ → ℕ → K}
local notation "ι" => algebraMap K F

/-- WW and GG have no table among their arguments. -/
theorem run_identity (hZ : P.Z) (h : Sat S P x W) (μ : Mask K F) (c : ℕ → Coin F) :
    let v := view S P W c μ
    runc S P x c v.m (nat v.s) = dot (W' S P c) (ff (put μ.1 W) c) + dot (GG S c) (nat μ.2) ∧
    (∀ p, p < 97 ∨ 236 < p → GG S c p = 0) ∧
    (∀ p < 256, p < 64 ∨ 96 < p → ∀ ν, row (WW S P c) ν p = 0) ∧
    W' S P c 96 = lam2 c * eqn 6 (ϑ c) 42 := by
  refine ⟨Eq.trans ?_ (ident S P (sat_put S hZ h μ.1) (nat μ.2) c), fun _ => GG_off S c,
    fun _ hp hh => WW_row S c hZ hp hh, W'_96 S c hZ⟩
  have e : ∀ i ∈ range 64, nat (view S P W c μ).s i = ss S (put μ.1 W) c i := fun i hi => by
    simp only [view, nat, dif_pos (mem_range.mp hi)]
  have a : ∑ i ∈ range 64, nn S P c i * nat (view S P W c μ).s i
      = ∑ i ∈ range 64, nn S P c i * ss S (put μ.1 W) c i := sum_congr rfl fun i hi => by rw [e i hi]
  have b : ∀ n, ∑ i ∈ range 64, ι S.x ^ i * nat (view S P W c μ).s i ^ 2 ^ n
      = ∑ i ∈ range 64, ι S.x ^ i * ss S (put μ.1 W) c i ^ 2 ^ n := fun n =>
    sum_congr rfl fun i hi => by rw [e i hi]
  simp only [runc, a, b]
  simp only [view]

/-- test: validity is needed.  If the statement differs from the table's public words by d, the two sides
differ by α⁸ d̃(y) ∏ℓ ∏ϑ. -/
theorem run_identity_false_stmt (h : Sat S P x W) (d : Fin 8 → K) (G : ℕ → F) (c : ℕ → Coin F) :
    runc S P (x + d) c (sent S P W G c) (ss S W c) = dot (W' S P c) (ff W c) + dot (GG S c) G
      + α c ^ 8 * ext 3 (y c) (fun i => ι (nat d i)) 0 * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e := by
  have r : ∀ (y m m' : ℕ → F) a b n, sumRun y m m' (a + b) n = sumRun y m m' a n + b * ∏ e ∈ range n, y e := by
    intro y m m' a b n
    induction n with
    | zero => simp [sumRun]
    | succ n ih => rw [sumRun, sumRun, ih, prod_range_succ]; ring
  rw [← ident S P h G c]
  simp only [runc, nat_add, map_add, ext_plus]
  have q : ∀ a b c d e : F, a + e + b + c + d = a + b + c + d + e := by intros; ring
  rw [mul_add (α c ^ 8), ← add_assoc _ (α c ^ 8 * _), r (ℓ c), q (sumRun (ℓ c) _ _ _ 8), r (ϑ c)]

omit [CharP F 2] in
/-- Γ carries the weights of the sum on the right -/
theorem gamma_weights (c : ℕ → Coin F) : ip (Γ S P c) W =
    ∑ l ∈ range 2, (η c ^ (l + 1) * va S P W c 2 (l + 1) + αl c (l + 1) * va S P W c 0 (l + 1)
      + α c * αl c (l + 1) * va S P W c 1 (l + 1)) + α c ^ 5 * ext 14 (sh 6 (y c)) (ww P W 3) 0
      + α c ^ 8 * ∑ i ∈ range 8, eqn 3 (y c) i * ι (W 64 (168 + i)) := by
  have v : ∀ κ l, ext 20 (y c) (lw S (ww P W) κ (l + 1)) 0 = va S P W c κ (l + 1) := fun κ l =>
    congrArg (fun A => ext 20 (y c) A 0) (funext fun v => (lane_eval S P W κ l v _).symm)
  simp only [ip_Γ, gam, v]

/-- ext is the multilinear extension in the first e variables: lin is its restriction to variable e,
true polynomials have degree at most 2, and σ₆ times the 63 coefficients of the n1 message gives back the sum -/
theorem true_polynomials (h : Sat S P x W) (c : ℕ → Coin F) :
    (∀ e (r A : ℕ → F) p t, (lin e r A p).eval t = ext (e + 1) (Function.update r e t) A p) ∧
    (∀ e, (h2 S P W c e).natDegree ≤ 2) ∧ (∀ n m A B (r : ℕ → F) e, (hS n m A B r e).natDegree ≤ 2) ∧
    ∀ t, (σ6 S).eval t * ∑ i : Fin 63, tv S P W 0 c (n1 i) * t ^ (i : ℕ) = (h1 S P W c).eval t := by
  refine ⟨fun e r A p t => ?_, fun e => hE_deg 19 3 _ (fun l => η c ^ l) _ _ _ _ e, hS_deg, node_quotient_eval h c⟩
  have q : ext e (Function.update r e t) = ext e r := by
    funext A p
    refine sum_congr rfl fun j _ => congrArg (· * _) (prod_congr rfl fun i hi => ?_)
    rw [Function.update_of_ne (mem_range.mp hi).ne]
  rw [lin_eval, ext_succ, q, Function.update_self]

/-- 140 pads at distinct positions, in their fixed places -/
theorem pad_places : Fintype.card Pad = 140 ∧ Function.Injective pos ∧ (∀ i, pos (n1 i) = 128 + i) ∧
    pos (n2 0 false) = 97 ∧ pos (n2 15 false) = 127 ∧ pos (n2 15 true) = 191 ∧ pos (l4 5 true) = 236 ∧
    ∀ k k', rnd k < rnd k' → ord k < ord k' :=
  ⟨pad_card, pos_inj, by decide, rfl, rfl, rfl, rfl, by decide +kernel⟩
end NodeHiding.HidingResults
