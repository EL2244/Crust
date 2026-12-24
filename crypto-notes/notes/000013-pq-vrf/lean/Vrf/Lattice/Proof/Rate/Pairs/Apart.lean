import Vrf.Lattice.Proof.Rate.Plan
/-! # The coefficients of an end are independent -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Finset Function Vrf.Leftover Vrf.Streams Streams
open scoped ENNReal
namespace Pairs
variable {P : Params}

def putPoly (f : R) (k : Fin 256) (a : ℤ) : R := .of (update (fun u => f u) k a)
def putVec {n : ℕ} (v : Lattice.Vec n) (j : Fin n × Fin 256) (a : ℤ) : Lattice.Vec n := update v j.1 (putPoly (v j.1) j.2 a)
def putBlocks {r n : ℕ} (v : Blocks r n) (j : Fin r × Fin n × Fin 256) (a : ℤ) : Blocks r n := update v j.1 (putVec (v j.1) j.2 a)
theorem each_at {α : Type} {n : ℕ} (p : PMF α) (i : Fin n) {β : Type} (μ : PMF β) (put : α → β → α)
    (h : ∀ g, mean p g = mean p fun x => mean μ fun b => g (put x b)) (g : (Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => p) g = mean (each n fun _ => p) fun v => mean μ fun b => g (update v i (put (v i) b)) := by
  rw [mean_each_update _ i, mean_each_update _ i fun v => mean μ _, h]
  simp only [update_self, update_idem]
  exact mean_congr _ fun x _ => mean_comm _ _ _
theorem vec_at (p : PMF ℤ) {n : ℕ} (j : Fin n × Fin 256) (g : Lattice.Vec n → ℝ≥0∞) :
    mean (vecLaw p n) g = mean (vecLaw p n) fun v => mean p fun a => g (putVec v j a) :=
  each_at (α := R) (each 256 fun _ => p) j.1 p (fun x a => putPoly x j.2 a)
    (fun g => (mean_each_update (fun _ => p) j.2 g).trans (mean_comm _ _ _)) g
theorem blocks_at (p : PMF ℤ) {r n : ℕ} (j : Fin r × Fin n × Fin 256) (g : Blocks r n → ℝ≥0∞) :
    mean (blocksLaw p r n) g = mean (blocksLaw p r n) fun v => mean p fun a => g (putBlocks v j a) :=
  each_at _ j.1 p (fun x a => putVec x j.2 a) (vec_at p j.2) g
/-- The coefficient of the state that a symbol reads, its law, and the state with another value there. -/
def coef (y : State P) : Sym P → ℤ
  | .inl j => y.1 j
  | .inr (.inl j) => y.2.1 j.1 j.2
  | .inr (.inr (.inl j)) => y.2.2.1 j.1 j.2.1 j.2.2
  | .inr (.inr (.inr j)) => y.2.2.2 j.1 j.2.1 j.2.2
def law : Sym P → PMF ℤ
  | .inl _ => cIn P
  | .inr (.inl _) => zIn P
  | .inr (.inr (.inl _)) => maskLaw P P.L1
  | .inr (.inr (.inr _)) => maskLaw P P.L2
def put (y : State P) : Sym P → ℤ → State P
  | .inl j, a => (update y.1 j a, y.2)
  | .inr (.inl j), a => (y.1, putVec y.2.1 j a, y.2.2)
  | .inr (.inr (.inl j)), a => (y.1, y.2.1, putBlocks y.2.2.1 j a, y.2.2.2)
  | .inr (.inr (.inr j)), a => (y.1, y.2.1, y.2.2.1, putBlocks y.2.2.2 j a)
theorem putVec_apply {n : ℕ} (v : Lattice.Vec n) (j j' : Fin n × Fin 256) (a : ℤ) :
    putVec v j a j'.1 j'.2 = if j' = j then a else v j'.1 j'.2 := by
  obtain ⟨i, k⟩ := j
  obtain ⟨i', k'⟩ := j'
  by_cases e : i' = i
  · subst e; simp [putVec, putPoly, update_apply]
  · simp [putVec, e]
theorem putBlocks_apply {r n : ℕ} (v : Blocks r n) (j j' : Fin r × Fin n × Fin 256) (a : ℤ) :
    putBlocks v j a j'.1 j'.2.1 j'.2.2 = if j' = j then a else v j'.1 j'.2.1 j'.2.2 := by
  obtain ⟨i, k⟩ := j
  obtain ⟨i', k'⟩ := j'
  by_cases e : i' = i
  · subst e; simp [putBlocks, putVec_apply]
  · simp [putBlocks, e]
theorem coef_put (y : State P) (j j' : Sym P) (a : ℤ) : coef (put y j a) j' = if j' = j then a else coef y j' := by
  rcases j with j | j | j | j <;> rcases j' with j' | j' | j' | j' <;>
    simp [coef, put, putVec_apply, putBlocks_apply, update_apply]
theorem anew (j : Sym P) (g : State P → ℝ≥0∞) : mean (inside P) g = mean (inside P) fun y => mean (law j) fun a => g (put y j a) := by
  simp only [inside, Draw.parts, Streams.both, mean_bind, mean_map]
  rcases j with j | j | j | j
  · rw [mean_each_update _ j, mean_comm]
    refine mean_congr _ fun c _ => (mean_comm _ _ _).trans (mean_congr _ fun z _ => (mean_comm _ _ _).trans
      (mean_congr _ fun m _ => mean_comm _ _ _))
  · refine mean_congr _ fun c _ => (vec_at _ j _).trans (mean_congr _ fun z _ => (mean_comm _ _ _).trans
      (mean_congr _ fun m _ => mean_comm _ _ _))
  · exact mean_congr _ fun c _ => mean_congr _ fun z _ => (blocks_at _ j _).trans (mean_congr _ fun m _ => mean_comm _ _ _)
  · exact mean_congr _ fun c _ => mean_congr _ fun z _ => mean_congr _ fun m _ => blocks_at _ j _
theorem apart (j : Sym P) {r : State P → ℝ≥0∞} (h : ∀ y a, r (put y j a) = r y) (g : ℤ → ℝ≥0∞) :
    mean (inside P) (fun y => r y * g (coef y j)) = mean (inside P) r * mean (law j) g := by
  rw [anew j, ← mean_mul_const]
  simp only [h, coef_put, if_true, mean_mul]

end Pairs
end Vrf.Lattice.Rate
