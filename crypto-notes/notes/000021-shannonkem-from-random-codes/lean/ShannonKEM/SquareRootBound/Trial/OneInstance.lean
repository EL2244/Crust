import ShannonKEM.Background.Circuits.Elimination
import ShannonKEM.Background.FixedWeight
/-! This file turns a distinguisher `g` for instances in systematic form (I | C) into a
distinguisher `trial` that applies to any columns of one fixed instance, and bounds its cost
(`Distinguisher.full`). -/
noncomputable section
namespace ShannonKEM
open Classical Sum
/-- Linear arithmetic, after equations between polynomials have been used to rewrite. -/
macro "lin" : tactic => `(tactic| first | grind (ematch := 0) (splits := 1) -ext -funext -mbtc | linarith)
variable {B Ω Θ ι ι' κ κ' μ α α' β γ ρ J : Type} {t G G' : ℕ}
/-- A matrix with one more column, `none`, for the syndrome. -/
abbrev Augmented (ι κ : Type) : Type := Table ι (Option κ)
/-- The matrix `C` with the syndrome `u + C v`. -/
def plant [Fintype κ] (u : ι → Bit) (v : κ → Bit) (C : Table ι κ) : Augmented ι κ := fun i o => o.elim (u i + C i ⬝ᵥ v) (C i)
/-- The columns of `H` that `τ` selects, with the syndrome `H e` of the whole matrix. -/
def view [Fintype μ] (e : μ → Bit) (τ : κ → μ) (H : Table ι μ) : Augmented ι κ := fun i o => o.elim (H i ⬝ᵥ e) fun j => H i (τ j)

/-- `Distinguisher bx G g` says that `g M` is the acceptance probability, on input `M`, of a
randomized test made of `G` gates and one query to the subroutine `bx`. -/
def Distinguisher (bx : Ω → (B → Bit) → Prop) (G : ℕ) (g : Table ι κ → ℚ) : Prop :=
  ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ) (prep : Θ → Table ι κ → B → Bit),
    (∀ θ, Cost G (ent id) (vec (prep θ))) ∧ ∀ M, g M = avg fun θ => Pr fun ω => bx ω (prep θ M)
variable {bx : Ω → (B → Bit) → Prop}
theorem Distinguisher.range [Finite Ω] [Nonempty Ω] {g : Table ι κ → ℚ} (h : Distinguisher bx G g) (M) : 0 ≤ g M ∧ g M ≤ 1 := by
  obtain ⟨Θ, _, _, prep, -, e⟩ := h
  rw [e]; exact avg_01 fun _ => avg_01 fun _ => ind_01 _
/-- A distinguisher stays one if a randomized circuit of `G'` gates prepares its input. -/
theorem Distinguisher.comp [Finite Θ] [Nonempty Θ] {g : Table ι κ → ℚ} (h : Distinguisher bx G g) (tr : Θ → Table ι' κ' → Table ι κ)
    (c : ∀ θ, Cost G' (ent id) (ent (tr θ))) : Distinguisher bx (G' + G) fun M => avg fun θ => g (tr θ M) := by
  obtain ⟨Θ', _, _, prep, d, e⟩ := h
  refine ⟨Θ × Θ', inferInstance, inferInstance, fun θ M => prep θ.2 (tr θ.1 M), fun θ => (c θ.1).bind fun V _ s => ?_, fun M => by simp only [avg_prod, e]⟩
  exact (d θ.2).pull (tr θ.1) (fun _ ⟨i, j, q⟩ => q ▸ s _ ⟨i, j, rfl⟩) fun _ ⟨i, q⟩ => ⟨_, ⟨i, rfl⟩, q⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype α'] [Fintype β] [Fintype γ] [Fintype ρ] [Fintype J]
def asc : (α ⊕ α') ⊕ γ → α ⊕ α' ⊕ γ := Sum.elim (Sum.elim inl (inr ∘ inl)) (inr ∘ inr)
/-- Select the rows `row` of `M`, eliminate with the pivot columns `piv`, and keep the columns
`rest`. -/
def red (row : (α ⊕ α' ⊕ γ) ↪ ρ) (piv : α → J) (rest : β → J) (M : Table ρ J) : Table ((α ⊕ α') ⊕ γ) β :=
  fun i o => sys.G (fun a i => M (row.1 i) (piv a)) (elements α) (fun i => M (row.1 i) (rest o)) (asc i)
/-- Distinct rows and columns of a uniform matrix form a uniform matrix. -/
theorem unif_cols (row : ι ↪ ρ) (σ : κ ↪ J) : Unif fun (M : Table ρ J) j i => M (row.1 i) (σ.1 j) :=
  ((unif_restrict σ.2).comp unif_flip).comp (unif_restrict row.2)
/-- The other columns are still uniform after the elimination, since it is invertible and depends
only on the pivot columns. -/
theorem unif_red (row : (α ⊕ α' ⊕ γ) ↪ ρ) (σ : (α ⊕ β) ↪ J) : Unif (red row (σ.1 ∘ inl) (σ.1 ∘ inr)) := by
  have u : Unif fun (N : α ⊕ β → α ⊕ α' ⊕ γ → Bit) o => sys.G (N ∘ inl) (elements α) (N (inr o)) := fun f => by
    rw [avg_elim]
    exact (avg_congr fun P => (Unif.of_inj (sys_inj P (elements α))).pi f).trans (avg_const _)
  exact (((unif_restrict (e := asc) (by rintro ((a | a) | a) ((b | b) | b) <;> simp [asc])).comp unif_flip).comp u).comp (unif_cols row σ)
/-- A choice of columns, extended so that the syndrome stays the syndrome and is not a pivot. -/
def optInj (π : (α ⊕ β) ↪ κ) : (α ⊕ Option β) ↪ Option κ :=
  ⟨Sum.elim (fun a => some (π.1 (inl a))) (Option.map (π.1 ∘ inr)), by
    rintro (a | _ | a) (b | _ | b) <;> simp⟩
/-- Add uniform combinations of the additional checks `γ` to the other rows, and run `g` on
those. -/
def stir (g : Augmented ι β → ℚ) (M : Augmented (ι ⊕ γ) β) : ℚ := avg fun R => g (recombine (M ∘ inl) R (M ∘ inr))
/-- A trial randomly permutes the columns of `M` other than the syndrome, performs Gaussian
elimination, adds random combinations of the additional checks to the other rows, and queries `g` on
the result. -/
def trial (row : (α ⊕ α' ⊕ γ) ↪ ρ) (g : Augmented (α ⊕ α') β → ℚ) (M : Augmented ρ (α ⊕ β)) : ℚ :=
  avg fun π : (α ⊕ β) ↪ (α ⊕ β) => stir g (red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr) M)
/-- The gates of the elimination and of recombining the rows, for `a` pivots, `a'` further rows, `b`
further columns and `c` additional checks. -/
def trialCost (a a' b c : ℕ) : ℕ :=
  a * ((1 + (a' + c)) * ((a' + c) * 2 + 3) + (a + (a' + c)) * 2 + (a + b + 1) * ((1 + (a' + c)) * 2 + (a + (a' + c)) * 2)) + (a + a') * ((b + 1) * (c * 2 + 1))
/-- A trial is again a distinguisher, with `trialCost` more gates. -/
theorem Distinguisher.full (row : (α ⊕ α' ⊕ γ) ↪ ρ) {g : Augmented (α ⊕ α') β → ℚ} (h : Distinguisher bx G g) :
    Distinguisher bx (trialCost (Nat.card α) (Nat.card α') (Nat.card β) (Nat.card γ) + G) (trial row g) := by
  have h1 := h.comp (fun (R : Table (α ⊕ α') γ) (M : Augmented ((α ⊕ α') ⊕ γ) β) => recombine (M ∘ inl) R (M ∘ inr)) fun R => Cost.ent fun i o =>
    C1.op (n := 0) (· + ·) (Has.c1 (.inl ⟨_, _, rfl⟩)) (C1.dot (x := fun _ => R i) (fun _ => .const _) fun c => .inl ⟨inr c, o, rfl⟩)
  have h2 := h1.comp (fun (π : (α ⊕ β) ↪ (α ⊕ β)) => red row ((optInj π).1 ∘ inl) ((optInj π).1 ∘ inr)) fun π =>
    (sys.cost sys_cost (M := fun (M : Augmented ρ (α ⊕ β)) j i => M (row.1 i) j) ((optInj π).1 ∘ inl) (fun j i => .inl ⟨_, _, rfl⟩) (elements α)).out
      fun _ ⟨i, o, q⟩ => .inl ⟨(optInj π).1 (inr o), asc i, q⟩
  simp only [Nat.card_sum, Finite.card_option, Nat.card_unique, length_elements, Nat.zero_add] at h2
  rw [trialCost, Nat.add_assoc]; exact h2

/-- The probability that `g` accepts a uniform matrix `C` with the syndrome `(u, 0) + C v` of a
uniform vector `(u, v)` of weight `t`. -/
def acceptsSyndrome (t : ℕ) (g : Augmented (α ⊕ α') β → ℚ) : ℚ :=
  avg fun w : OfWeight (α ⊕ β) t => avg fun C => g (plant (Sum.elim (w.1 ∘ inl) fun _ => 0) (w.1 ∘ inr) C)

end ShannonKEM
