import MerklePuzzles.Method.Function
import MerklePuzzles.Method.Elimination

/-!
# One evaluation of Φ costs `n ^ o(1)` (Lemma 10.2)

It looks up the entries of the index on one hyperedge, adds them, and makes one Gaussian elimination.
-/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model]

namespace Local
variable {X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)] {m k : ℕ → ℕ}

@[locality] theorem fin_castAdd {i : ∀ N, X N → Fin (m N)} (h : Local i) : Local fun N x => Fin.castAdd (k N) (i N x) :=
  h.recode fun _ _ => rfl

@[locality] theorem fin_natAdd [Param m] {i : ∀ N, X N → Fin (k N)} (h : Local i) :
    Local fun N x => Fin.natAdd (m N) (i N x) :=
  ((Local.param m).add h.fin_val).recode fun _ _ => rfl

@[locality] theorem fin_succAbove {p : ∀ N, X N → Fin (m N + 1)} {i : ∀ N, X N → Fin (m N)} (hp : Local p)
    (hi : Local i) : Local fun N x => (p N x).succAbove (i N x) := by
  have : Local fun N x => if (i N x).val < (p N x).val then (i N x).val else (i N x).val + 1 := by locality
  exact this.recode fun N x => congrArg Words.single (apply_ite Fin.val _ (i N x).castSucc (i N x).succ).symm

@[locality] theorem prod_sum {I : ℕ → Type} {_ : ∀ N, Fintype (I N)} [∀ N, AddCommMonoid (Y N)]
    [∀ N, AddCommMonoid (Z N)] {f : ∀ N, X N → I N → Y N × Z N}
    (h : Local fun N x => (∑ i, (f N x i).1, ∑ i, (f N x i).2)) : Local fun N x => ∑ i, f N x i :=
  h.of_eq fun _ _ => Prod.ext Prod.fst_sum.symm Prod.snd_sum.symm

end Local

variable {J P : ℕ → Type} {C : Type} [∀ N, AddCommGroup (J N)] [∀ N, AddCommGroup (P N)] [∀ N, Stored (J N)]
  [∀ N, Stored (P N)] [Stored C]

/-- The positions of a hyperedge, and the translations, are easy to compute. -/
structure Hypergraph.IsLocal (H : ∀ N, Hypergraph (J N) C (P N)) : Prop where
  place : Local fun N (p : C × J N) => (H N).place p.1 p.2
  sub_edges : Local fun N (p : J N × J N) => p.1 - p.2
  sub_places : Local fun N (p : P N × P N) => p.1 - p.2

variable [∀ N, Numbered (P N)] [Index P] [Fintype C] [Numbered C] [Index fun _ => C] {H : ∀ N, Hypergraph (J N) C (P N)}

/-- **Φ is local.** -/
theorem Hypergraph.IsLocal.function (h : Hypergraph.IsLocal H) (q D κ : ℕ → ℕ) [∀ N, Fact (q N).Prime] [Param q]
    [Small q] [Param D] [Small D] [Param κ] :
    Local fun N (p : Table C (P N) (Entry (ZMod (q N)) (D N) (κ N)) × J N) =>
      (H N).Φ (ZMod (q N)) (D N) (κ N) p.1 p.2 := by
  have := h.place
  have : Local fun N (σ : Entry (ZMod (q N)) (D N) (κ N)) => valueOfSums σ :=
    Local.formula (fun N σ => if IsUnit (pivots (Fin.castAdd (κ N)) σ.2) then some (residue σ) else none)
      fun _ _ => by unfold valueOfSums; congr
  simp only [Hypergraph.Φ_eq]
  locality

end MerklePuzzles
