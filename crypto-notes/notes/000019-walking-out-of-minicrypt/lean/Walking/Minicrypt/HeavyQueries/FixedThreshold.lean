import Walking.Minicrypt.HeavyQueries.ExchangingViews
/-! Tools for the heavy-query attack: weighted sums over executions, counts of the queries that Eve has not asked, and
the constants that belong to one fixed threshold. -/
namespace QueryModel
open Classical
set_option linter.unusedSectionVars false
variable {Q A RA RB Λ K : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]

theorem rle_of_eq {x y : Rat} (h : x = y) : x ≤ y := by grind

noncomputable def Randomness.wsum (D : Randomness Q A RA RB) (f : Execution Q A RA RB → Rat) : Rat :=
  total (fun ω => D.w ω * f ω)

theorem Randomness.wsum_mono (D : Randomness Q A RA RB) {f g : Execution Q A RA RB → Rat} (h : ∀ ω, f ω ≤ g ω) :
    D.wsum f ≤ D.wsum g :=
  total_mono (fun ω => Rat.mul_le_mul_of_nonneg_left (h ω) (D.w_nonneg ω))

theorem Randomness.wsum_add (D : Randomness Q A RA RB) (f g : Execution Q A RA RB → Rat) :
    D.wsum (fun ω => f ω + g ω) = D.wsum f + D.wsum g := by
  unfold Randomness.wsum; rw [← total_add]; exact total_congr (fun ω => by grind)

theorem Randomness.wsum_mass (D : Randomness Q A RA RB) (c : Rat) (p : Execution Q A RA RB → Prop) :
    D.wsum (fun ω => c * ind (p ω)) = c * D.mass p := by
  unfold Randomness.wsum Randomness.mass; rw [← total_mul]; exact total_congr (fun ω => by grind)

theorem Randomness.wsum_cells (D : Randomness Q A RA RB) {L : Type} (lab : Execution Q A RA RB → L)
    (f : Execution Q A RA RB → Rat) (h : ∀ l, 0 ≤ D.wsum (fun ω => ind (lab ω = l) * f ω)) :
    0 ≤ D.wsum f :=
  total_nonneg_of_cells lab _ (fun l => by
    have := h l
    unfold Randomness.wsum at this
    rwa [total_congr (ψ := fun a => ind (lab a = l) * (D.w a * f a)) (fun a => by grind)] at this)

theorem Randomness.wsum_nonneg (D : Randomness Q A RA RB) {f : Execution Q A RA RB → Rat} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ D.wsum f := total_nonneg (fun ω => Rat.mul_nonneg (D.w_nonneg ω) (h ω))

/-- Number of entries of X outside S. -/
noncomputable def fr (X S : List Q) : Nat := X.countP (fun x => decide (x ∉ S))

theorem fr_le (X S : List Q) : fr X S ≤ X.length := List.countP_le_length

theorem fr_cons_le (X S : List Q) (q : Q) : fr X (q :: S) ≤ fr X S := by
  unfold fr
  exact List.countP_mono_left (fun x _ hx => by simp at hx ⊢; exact hx.2)

theorem fr_cons_lt (X S : List Q) (q : Q) (hq : q ∈ X) (hS : q ∉ S) :
    fr X (q :: S) + 1 ≤ fr X S := by
  induction X with
  | nil => simp at hq
  | cons x X ih =>
    have h1 := fr_cons_le X S q
    unfold fr at *
    by_cases e : x = q
    · subst e; simp [hS] at *; omega
    · have := ih (by grind)
      simp only [List.countP_cons]
      by_cases c : x ∈ S <;> simp [c, e] at * <;> omega

/-- The constants of the analysis. -/
structure Params (nA nB : Nat) where
  ε : Rat
  θA : Rat
  θB : Rat
  cA : Rat
  cB : Rat
  dA : Rat
  dB : Rat
  lam : Rat
  N : Nat
  ε0 : 0 ≤ ε
  ε1 : 0 < 1 - 2 * ε
  θA0 : 0 ≤ θA
  θB0 : 0 ≤ θB
  hA : nB * θA ≤ ε
  hB : nA * θB ≤ ε
  cA0 : 0 ≤ cA
  cB0 : 0 ≤ cB
  hcA : θA ≤ cA * (1 - 2 * ε)
  hcB : θB ≤ cB * (1 - 2 * ε)
  dA0 : 0 ≤ dA
  dB0 : 0 ≤ dB
  lam0 : 0 ≤ lam
  hdA : lam ≤ dA * θA
  hdB : lam ≤ dB * θB
  hN : 1 ≤ lam * N

namespace Game
variable {nA nB : Nat} (G : Game Q A RA RB Λ K nA nB) (D : Randomness Q A RA RB) (c : Params nA nB)
  (k0 : K)

theorem qa_mono {t : Nat} (ω : Execution Q A RA RB) {q : Q} (hq : q ∈ G.qa t ω) :
    ∀ d, t + d ≤ G.T → q ∈ G.qa (t + d) ω := by
  intro d
  induction d with
  | zero => intro _; exact hq
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, G.qa_succ _ _ (by omega)]
    exact List.mem_append_left _ (ih (by omega))

theorem qb_mono {t : Nat} (ω : Execution Q A RA RB) {q : Q} (hq : q ∈ G.qb t ω) :
    ∀ d, t + d ≤ G.T → q ∈ G.qb (t + d) ω := by
  intro d
  induction d with
  | zero => intro _; exact hq
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, G.qb_succ _ _ (by omega)]
    exact List.mem_append_left _ (ih (by omega))

def Tracked (t : Nat) (m : Λ) (P : List (Q × A)) (Z : Execution Q A RA RB → Prop) : Prop :=
  ∀ ω, Z ω → G.Cell t m P ω → G.Good t P ω

theorem le_of_scaled {e x θ cc y : Rat} (he : 0 < e) (hy : 0 ≤ y) (h : e * x ≤ θ * y)
    (hc : θ ≤ cc * e) : x ≤ cc * y := by
  have a := Rat.mul_le_mul_of_nonneg_right hc hy
  apply Rat.not_lt.1
  intro hlt
  have := Rat.mul_lt_mul_of_pos_left hlt he
  grind

end Game
end QueryModel
