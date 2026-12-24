import MaxCutOneWay.Function.Pairs
import MerklePuzzles.Method.FunctionCost

/-!
# Φ is the function of the companion paper (note 000076)

The companion paper defines Φ on any partite hypergraph. Ours has the edges of the graph as its positions and the
cliques as its hyperedges. So Φ is nearly injective, and one evaluation is cheap.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Matrix

/-- A table, in the form that the companion paper uses. -/
abbrev Labels (k b : ℕ) (V : Type) : Type := Table (Fin (k.choose 2)) (Fin b × Fin b) V

section
variable (k b : ℕ) [two : Fact (2 ≤ k)] [NeZero b]

/-- The hypergraph of the cliques. -/
def cliques : Hypergraph (Clique k b) (Fin (k.choose 2)) (Fin b × Fin b) where
  place t j := (j (nthPair t).1, j (nthPair t).2)
  place_add _ _ _ := rfl
  eq_of_place j j' same := by
    have edge {p p' : Fin k} (lt : p < p') : j p = j' p ∧ j p' = j' p' := by
      obtain ⟨t, ht⟩ := (exists_nthPair (p := (p, p'))).2 lt
      simpa [ht] using same t
    funext p
    rcases Nat.eq_zero_or_pos p with zero | pos
    · exact (edge (p' := ⟨1, two.out⟩) (show p.val < 1 by omega)).1
    · exact (edge (p := ⟨0, p.pos⟩) pos).2

variable {k b} {r l : ℕ} {F : Type}

/-- Gather the labels that all the tables of an index give to each edge. -/
def byEdge : Description k b r l F ≃ Labels k b (Entry F r l) where
  toFun s e := (s.1 e.1 e.2.1 e.2.2, fun i => s.2 i e.1 e.2.1 e.2.2)
  invFun s := (fun t u v => (s (t, u, v)).1, fun i t u v => (s (t, u, v)).2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Field F]

theorem Φ_eq (s : Description k b r l F) (j : Clique k b) : Φ s j = (cliques k b).Φ F r l (byEdge s) j := by
  have sums : (cliques k b).sum (byEdge s) j = (weight s.1 j, fun i => weight (s.2 i) j) :=
    Prod.ext Prod.fst_sum (Prod.snd_sum.trans (funext fun i => Finset.sum_apply ..))
  rw [Hypergraph.Φ, sums]
  rfl

variable [Fintype F]

/-- Φ is defined with constant probability, and its value usually determines the clique. -/
theorem almostInjective_Φ {β : ℝ} (long : (b : ℝ) ^ k ≤ β * (Fintype.card F : ℝ) ^ l) :
    AlmostInjective (Φ : Description k b r l F → _) β := by
  obtain ⟨defined, collisions⟩ :=
    (cliques k b).almostInjective (F := F) (D := r) (κ := l) (β := β) (by simpa using long)
  constructor <;> simp only [Φ_eq]
  · exact fun j => (defined j).trans_eq (pr_unif_equiv byEdge _).symm
  · exact fun j j' ne => le_of_eq_of_le (pr_unif_equiv byEdge fun s =>
      (cliques k b).Φ F r l s j ≠ none ∧ (cliques k b).Φ F r l s j = (cliques k b).Φ F r l s j') (collisions j j' ne)

theorem recovery_byEdge (inverter : Description k b r l F × (Fin l → F) → Law (Clique k b)) :
    (recovery ((cliques k b).Φ F r l) fun p => inverter (byEdge.symm p.1, p.2)) = recovery Φ inverter := by
  rw [recovery, ← ex_unif_equiv byEdge]
  simp only [recovery, Φ_eq, Equiv.symm_apply_apply]

end

/-! ## Costs -/

variable [Scale] [Model] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {k b r l q : ℕ → ℕ} [Param b]

@[locality] theorem local_fin_sub {u v : ∀ N, X N → Fin (b N)} (hu : Local u) (hv : Local v) :
    Local fun N x => u N x - v N x :=
  ((((Local.param b).sub hv.fin_val).add hu.fin_val).mod (.param b)).recode fun _ _ => rfl

variable [Param k] [Param r] [Param l]

theorem local_byEdge : Local fun N (s : Description (k N) (b N) (r N) (l N) (Y N)) => byEdge s :=
  .formula (fun N s (e : Fin ((k N).choose 2) × Fin (b N) × Fin (b N)) =>
    (s.1 e.1 e.2.1 e.2.2, fun i => s.2 i e.1 e.2.1 e.2.2)) fun _ _ => rfl

theorem local_byEdge_symm : Local fun N (s : Labels (k N) (b N) (Entry (Y N) (r N) (l N))) => byEdge.symm s :=
  .formula (fun N s => (fun t u v => (s (t, u, v)).1, fun i t u v => (s (t, u, v)).2 i)) fun _ _ => rfl

variable [Small k] [∀ N, Fact (2 ≤ k N)] [∀ N, NeZero (b N)]

@[locality] theorem local_place {t : ∀ N, X N → Fin ((k N).choose 2)} {j : ∀ N, X N → Clique (k N) (b N)}
    (ht : Local t) (hj : Local j) : Local fun N x => (cliques (k N) (b N)).place (t N x) (j N x) :=
  .formula (fun N x => (j N x (nthPair (t N x)).1, j N x (nthPair (t N x)).2)) fun _ _ => rfl

/-- One evaluation adds up the labels of a clique and makes one Gaussian elimination. -/
theorem local_Φ [∀ N, Fact (q N).Prime] [Param q] [Small q] [Small r] :
    Local fun N (p : Description (k N) (b N) (r N) (l N) (ZMod (q N)) × Clique (k N) (b N)) => Φ p.1 p.2 := by
  have := local_byEdge (k := k) (b := b) (r := r) (l := l) (Y := fun N => ZMod (q N))
  have : Local fun N (sums : Entry (ZMod (q N)) (r N) (l N)) => valueOfSums sums :=
    .formula (fun N sums => if IsUnit (pivots (Fin.castAdd (l N)) sums.2) then some (residue sums) else none)
      fun _ _ => by unfold valueOfSums; congr
  simp only [Φ_eq, Hypergraph.Φ_eq]
  locality

end MaxCutOneWay
