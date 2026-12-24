import FunctionInversion.Locations

/-!
# Configurations, overlap and γ

Definitions 7.1 and 7.2. A configuration is a family `e` of locations and a partial assignment `ρ` that fixes their
histories. Everything here is a function of `g : U → Y` through the extension `ρ.extend g`, which is a uniform extension
of `ρ` when `g` is uniform.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting]

/-- A configuration has more than `m₀` locations. -/
def m₀ : ℕ := n / (L * P ^ 2)

/-- The threshold for a small overlap. It is the analogue of `T² / N`. -/
def β : ℝ := (P : ℝ) ^ 7 * t / m₀

theorem m₀_le : m₀ * (L * (P : ℝ) ^ 2) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (L * P ^ 2)

theorem m₀_large : (L : ℝ) ^ 18 ≤ m₀ := by
  have small : P ^ 2 ≤ L := L_eq ▸ Nat.pow_le_pow_right (NeZero.pos P) (by norm_num)
  have : L ^ 18 ≤ m₀ := (Nat.le_div_iff_mul_le (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos P) 2))).2 <|
    calc L ^ 18 * (L * P ^ 2) ≤ L ^ 18 * (L * L) := by gcongr
      _ = L ^ 20 := by ring
      _ ≤ n := Setting.many_values
  exact_mod_cast this

theorem m₀_pos : (0 : ℝ) < m₀ := (pow_pos L_pos _).trans_le m₀_large

positivity_lemma m₀_pos

theorem β_pos : 0 < β := by rw [β]; positivity

instance : NeZero m₀ := ⟨(Nat.cast_pos.1 m₀_pos).ne'⟩

theorem le_m₀ : n ≤ 2 * (m₀ * (L * (P : ℝ) ^ 2)) := by
  have lt : n < m₀ * (L * P ^ 2) + L * P ^ 2 :=
    Nat.lt_div_mul_add (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos P) 2))
  have := Nat.le_mul_of_pos_left (L * P ^ 2) (NeZero.pos m₀)
  exact_mod_cast (by omega : n ≤ 2 * (m₀ * (L * P ^ 2)))

variable (ρ : Assignment U Y)

/-! ## Heavy points -/

open Classical in
/-- A point is *heavy* if a random run on a uniform extension queries it with probability above `1 / L ^ 5`. -/
def heavy : Finset U := {z | 1 / (L : ℝ) ^ 5 < 𝐄 y : Y, Pr[g : U → Y | z ∈ run y (ρ.extend g)]}

theorem mem_heavy {z : U} : z ∈ heavy ρ ↔ 1 / (L : ℝ) ^ 5 < 𝐄 y : Y, Pr[g : U → Y | z ∈ run y (ρ.extend g)] := by
  simp only [heavy, mem_filter, mem_univ, true_and]

theorem card_heavy : (#(heavy ρ) : ℝ) ≤ (L : ℝ) ^ 6 := by
  have : #(heavy ρ) * (1 / (L : ℝ) ^ 5) ≤ L :=
    calc #(heavy ρ) * (1 / (L : ℝ) ^ 5) = ∑ _z ∈ heavy ρ, 1 / (L : ℝ) ^ 5 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z, 𝐄 y : Y, Pr[g : U → Y | z ∈ run y (ρ.extend g)] :=
        (sum_le_sum fun z hz => ((mem_heavy ρ).1 hz).le).trans <|
          sum_le_univ_sum_of_nonneg fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
      _ = 𝐄 y : Y, 𝐄 g : U → Y, (#(run y (ρ.extend g)) : ℝ) := by simp only [← Law.ex_sum, sum_pr_mem]
      _ ≤ L := Law.ex_le_const _ fun y => Law.ex_le_const _ fun g => Nat.cast_le.2 (card_run y _)
  rwa [mul_one_div, div_le_iff₀ (pow_pos L_pos _), ← pow_succ'] at this

/-- The tree of `y` on the extensions of `ρ`, stopped just before its first heavy point. Its run is the paper's
`r_y`. -/
def lightTree (y : Y) : Tree U Y :=
  ((tree y).fix ρ).stopBefore (Meets · (heavy ρ)) fun _ _ sub h => h.mono sub (Subset.refl _)

theorem lightTree_subset (y : Y) (i : ℕ) (g : U → Y) : (lightTree ρ y).first i g ⊆ (tree y).first i (ρ.extend g) :=
  Tree.stopBefore_subset _ i g

theorem lightTree_eq {y : Y} {i : ℕ} {g : U → Y} (h : Disjoint ((tree y).first i (ρ.extend g)) (heavy ρ)) :
    (lightTree ρ y).first i g = (tree y).first i (ρ.extend g) :=
  Tree.stopBefore_eq _ (not_not_intro h)

/-! ## Transcripts -/

/-- On every extension of `ρ`, the history of `e` queries no free point. -/
def FixesHistory (e : Location) : Prop := ∀ g, history e (ρ.extend g) ⊆ ρ.domain

open Classical in
/-- If `ρ` fixes the history of `e`, then the queries of the segment at free points form a decision tree. -/
def segmentTree (e : Location) : Tree U Y :=
  if h : FixesHistory ρ e then
    { first := fun j => ((tree e.1).restrict ρ).first (e.2 * t + j)
      first_zero := fun g => sdiff_eq_empty_iff_subset.2 (h g)
      first_succ := fun j => Tree.first_succ _ (e.2 * t + j)
      next_determined := fun j => Tree.next_determined _ (e.2 * t + j) }
  else .idle

/-- The points of the *transcript*: the free points that the segment of `e` queries. -/
def σ (e : Location) : (U → Y) → Finset U := (segmentTree ρ e).first t

theorem σ_adaptive (e : Location) : Adaptive (σ ρ e) := Tree.adaptive _ t
theorem card_σ (e : Location) (g : U → Y) : #(σ ρ e g) ≤ t := Tree.card_first _ t g

section
variable {ρ} {e : Location}

theorem FixesHistory.first_eq (h : FixesHistory ρ e) (j : ℕ) (g : U → Y) :
    (segmentTree ρ e).first j g = (tree e.1).first (e.2 * t + j) (ρ.extend g) \ ρ.domain := by
  rw [segmentTree, dite_eq_left h]; rfl

theorem FixesHistory.σ_eq (h : FixesHistory ρ e) (g : U → Y) : σ ρ e g = throughSegment e (ρ.extend g) \ ρ.domain :=
  h.first_eq t g

theorem FixesHistory.query_eq_some (h : FixesHistory ρ e) {s : Fin t} {g : U → Y} {x : U} :
    (segmentTree ρ e).query s g = some x ↔ pointAt e s (ρ.extend g) = some x ∧ x ∉ ρ.domain := by
  simp only [pointAt, Tree.query_eq_some, h.first_eq, mem_sdiff, add_assoc]
  tauto

end

/-! ## Overlap and γ -/

/-- **Definition 7.2(a).** The *overlap* of the transcript of `e a` on `f`: the expected number of points that it shares
with the transcript of another location of the configuration. -/
def overlap {m : ℕ} (e : Fin (m + 1) → Location) (a : Fin (m + 1)) (f : U → Y) : ℝ :=
  given (σ ρ (e a)) (fun g => (∑ b ∈ univ.erase a, (#(σ ρ (e a) g ∩ σ ρ (e b) g) : ℝ)) / m) f

/-- **Definition 7.2(b).** If step `s` of the segment queries a free point `x` on `f`, this is the light tree of `f x`,
with the transcript substituted into it. Its run for uniform `s` and `g` is a sample from the paper's distribution
`𝒟`. -/
def offshoot (e : Location) (f : U → Y) (s : Fin t) : Tree U Y :=
  match (segmentTree ρ e).query s f with
  | some x => (lightTree ρ (f x)).fix (.of (σ ρ e f) f)
  | none => .idle

theorem offshoot_determined (e : Location) : DeterminedBy (σ ρ e) (offshoot ρ e) := fun f g agree => funext fun s => by
  have same := ((segmentTree ρ e).query_determined s).mono (Tree.first_mono _ s.2.le) f g agree
  have answers : Assignment.of (σ ρ e g) g = .of (σ ρ e f) f := (σ_adaptive ρ e).answers f g agree
  rw [offshoot, offshoot, same, answers]
  cases h : (segmentTree ρ e).query s f with
  | none => rfl
  | some x => simp only [agree x ((Tree.mem_first _).2 ⟨s, s.2, h⟩)]

/-- The probability that a random one of the trees `D s`, run on a uniform function, meets `V`. The paper calls it
`μ(V)`. -/
def hitChance (D : Fin t → Tree U Y) (V : Finset U) : ℝ := 𝐄 s : Fin t, Pr[g : U → Y | Meets ((D s).first L g) V]

/-- The probability that two independent such runs meet. -/
def meetChance (D : Fin t → Tree U Y) : ℝ := 𝐄 s : Fin t, 𝐄 g : U → Y, hitChance D ((D s).first L g)

/-- **Definition 7.2(c).** Given the transcript of `e` on `f`, the chance that two random steps of the segment query
free points whose runs meet. -/
def γ (e : Location) (f : U → Y) : ℝ := meetChance (offshoot ρ e f)

end FunctionInversion
