import GoldreichFromLpn.Definitions
import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-!
# Collections of local generators

Such collections can be padded, truncated and composed. So any polynomial stretch gives every polynomial stretch.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter

/-- A public parameter, and the output of a local generator on a uniform seed. The parameter decides which bits of the
seed each output passes to the predicate `Q`. -/
def view {X A B D : Type} [Finite A] (Q : (D → F2) → F2) (parameter : Law X) (wiring : X → B → D → A) :
    Law (X × (B → F2)) :=
  parameter.bind fun p => law fun seed : A → F2 => (p, fun o => Q fun j => seed (wiring p o j))

/-- Some collection of local generators stretches `n ^ a` bits to `n ^ b` bits, with negligible advantage. Its
hypergraph can be drawn to any precision. -/
def Stretches (a b : ℕ) : Prop :=
  ∃ (d : ℕ) (Q : Str d → F2) (hypergraph : ∀ n, Law (Tuples (n ^ a) (n ^ b) d)), PApprox enc hypergraph ∧
    Indistinguishable (fun n => view Q (hypergraph n) fun G => G) fun n => (hypergraph n).prod (unif _)

namespace Stretches
variable {a a' b b' c : ℕ}

/-- The bits of the seed and of the output may be indexed in any way. The seed may be shorter than `n ^ a`, and the
output longer than `n ^ b`. -/
theorem of_wiring {X A B : ℕ → Type} {D : Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
    [∀ n, Fintype (A n)] [∀ n, Coded (A n)] [∀ n, Fintype (B n)] [∀ n, Coded (B n)] [Fintype D] [Coded D]
    {Q : (D → F2) → F2} {parameter : ∀ n, Law (X n)} {wiring : ∀ n, X n → B n → D → A n}
    (secure : Indistinguishable (fun n => view Q (parameter n) (wiring n))
      fun n => (parameter n).prod (unif (B n → F2)))
    (samplable : PApprox enc parameter) (ne : b ≠ 0)
    (sizes : ∀ᶠ n in atTop, Fintype.card (A n) ≤ n ^ a ∧ n ^ b ≤ Fintype.card (B n))
    (efficient : PTime (ext enc X) (fun p => wiring p.1 p.2) := by polytime) (hX : PSpace enc X := by polytime)
    (hA : Listed enc A := by polytime) (hB : Listed enc B := by polytime) : Stretches a b := by
  obtain ⟨seedIndex, _, -⟩ := hA.exists_equivFin
  obtain ⟨outputIndex, -, _⟩ := hB.exists_equivFin
  have argIndex := Fintype.equivFin D
  have pos {n : ℕ} (i : Fin (n ^ b)) : 0 < n ^ a :=
    Nat.pow_pos (Nat.pos_of_ne_zero fun zero => by simpa [zero, ne] using i.pos)
  let graph (n : ℕ) (p : X n) : Tuples (n ^ a) (n ^ b) (Fintype.card D) := fun i j =>
    ⟨(if h : i.val < Fintype.card (B n) then
      (seedIndex n (wiring n p ((outputIndex n).symm ⟨i, h⟩) (argIndex.symm j))).val else 0) % n ^ a,
      Nat.mod_lt _ (pos i)⟩
  let cut (n : ℕ) (y : B n → F2) : Str (n ^ b) := fun i =>
    if h : i.val < Fintype.card (B n) then y ((outputIndex n).symm ⟨i, h⟩) else 0
  have hgraph : PTime (ext enc X) fun p => graph p.1 p.2 := by unfold graph; polytime
  have hcut : PTime (ext enc fun n => B n → F2) fun p => cut p.1 p.2 := by unfold cut; polytime
  refine ⟨_, fun z => Q fun j => z (argIndex j), fun n => (parameter n).map (graph n), samplable.map hgraph,
    (secure.map (f := fun n v => (graph n v.1, cut n v.2)) (Efficient.polySize (by efficient))).imp ?_⟩
  filter_upwards [sizes] with n ⟨short, long⟩ S ε h
  have inside (i : Fin (n ^ b)) := i.2.trans_le long
  convert h using 1 <;> simp only [view, Law.prod, Law.map_bind, Law.bind_map, unif_map, law_map] <;>
    refine Law.bind_congr (parameter n) fun p => ?_
  · rw [← law_comp (law_coordinates ((Fin.castLE_injective short).comp (seedIndex n).injective))]
    refine law_congr fun seed => Prod.ext rfl (funext fun i => ?_)
    simp only [graph, cut, inside, dite_true, Equiv.symm_apply_apply,
      Nat.mod_eq_of_lt ((seedIndex n _).2.trans_le short)]
    rfl
  · rw [← law_comp (law_coordinates ((outputIndex n).symm.injective.comp (Fin.castLE_injective long)))]
    simp only [cut, inside, dite_true]
    rfl

/-- A change of the security parameter from `n` to `k n`. -/
theorem rescale (h : Stretches a b) {k : ℕ → ℕ} (hk : PTime enc k) (ne : b' ≠ 0)
    (sizes : ∀ᶠ n in atTop, k n ^ a ≤ n ^ a' ∧ n ^ b' ≤ k n ^ b) : Stretches a' b' := by
  obtain ⟨d, Q, hypergraph, samplable, secure⟩ := h
  exact of_wiring (secure.comp k (sizes.mono fun n h => (Nat.le_self_pow ne n).trans h.2))
    (samplable.pull k hk) ne (by simpa using sizes)

/-- The second generator can be evaluated by a circuit that is given its hypergraph. -/
theorem polySize_second {d₁ d₂ : ℕ} (Q : Str d₂ → F2) :
    PolySize fun n (v : Samples (n ^ a) (n ^ b) d₁ × Tuples (n ^ b) (n ^ c) d₂) =>
      ((v.1.1, v.2), localFunction Q v.2 v.1.2) := by
  have : PTime (ext (enc : ℕ → Tree) fun _ => Str d₂) fun p => Q p.2 := .of_finite Q
  unfold localFunction
  exact Efficient.polySize (by efficient)

/-- The output of one generator is the seed of the next. -/
theorem trans (first : Stretches a b) (second : Stretches b c) (ne : c ≠ 0) : Stretches a c := by
  obtain ⟨d₁, Q₁, graph₁, samplable₁, secure₁⟩ := first
  obtain ⟨d₂, Q₂, graph₂, samplable₂, secure₂⟩ := second
  have inner := (secure₁.prod (.refl graph₂)).map (polySize_second Q₂)
  have outer := ((Indistinguishable.refl graph₁).prod secure₂).map (f := fun n v => ((v.1, v.2.1), v.2.2))
    (.of_isProj fun n => (IsProj.id.fst.prodMk IsProj.id.snd.fst).prodMk IsProj.id.snd.snd)
  have secure : Indistinguishable
      (fun n => view (fun z : Fin d₂ × Fin d₁ → F2 => Q₂ fun j => Q₁ fun j' => z (j, j')) ((graph₁ n).prod (graph₂ n))
        fun G o j => G.1 (G.2 o j.1) j.2)
      fun n => ((graph₁ n).prod (graph₂ n)).prod (unif (Str (n ^ c))) := by
    refine .trans (.of_eq fun n => ?_)
      (inner.trans (.trans (.of_eq fun n => ?_) (outer.trans (.of_eq fun n => rfl)))) <;>
      simp only [view, Law.prod, law, Law.map_bind, Law.bind_map, Law.bind_bind, Law.map_map] <;>
      exact Law.bind_congr (graph₁ n) fun _ => Law.bind_comm ..
  exact of_wiring secure (samplable₁.prod samplable₂) ne (by simp)

/-- **Any polynomial stretch gives every polynomial stretch,** by composing the generator with itself a constant number
of times. -/
theorem any_stretch {q s : ℕ} (h : Stretches q (q + 1)) (hq : 0 < q) (hs : s ≠ 0) : Stretches 1 s := by
  have step (j : ℕ) (le : q ≤ j) : Stretches (j * q) ((j + 1) * q) :=
    h.rescale (k := (· ^ j)) (by polytime) (by positivity) <| (eventually_gt_atTop 0).mono fun n pos => by
      simpa only [← pow_mul] using ⟨le_rfl, Nat.pow_le_pow_right pos (by linarith)⟩
  have chain (i : ℕ) : Stretches (q * q) ((q + i + 1) * q) := by
    induction i with
    | zero => exact step q le_rfl
    | succ i ih => exact ih.trans (step _ (by omega)) (by positivity)
  refine (chain (2 * q * s)).rescale (k := Nat.nthRoot (q * q)) (by polytime) hs ?_
  filter_upwards [eventually_ge_atTop ((1 + 2) ^ (q * q))] with n large
  obtain ⟨pos, below, above⟩ := nthRoot_bounds (Nat.mul_pos hq hq) large
  refine ⟨by rwa [pow_one], (Nat.pow_le_pow_left above s).trans ?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right pos (by linarith [Nat.zero_le (q * q)])

/-- Drawing the hypergraph from fair coins changes it only negligibly. -/
theorem localGeneratorExists (h : Stretches 1 b) : LocalGeneratorExists (· ^ b) := by
  have seeds (a : ℕ → ℕ) (eq : ∀ n, a n = n) {d : ℕ} {Q : Str d → F2} {hypergraph : ∀ n, Law (Tuples (a n) (n ^ b) d)}
      (samplable : PApprox enc hypergraph)
      (secure : Indistinguishable (fun n => view Q (hypergraph n) fun G => G) fun n => (hypergraph n).prod (unif _)) :
      LocalGeneratorExists (· ^ b) := by
    obtain rfl : a = fun n => n := funext eq
    obtain ⟨drawn, exact, close⟩ := samplable.exists_sample .self
    have negligible := Level.of_le_inv_two_pow (L := Polynomially) (.of_forall fun _ => le_rfl)
    exact ⟨d, Q, drawn, samplable_iff.2 exact, .trans (.of_close negligible (.of_forall fun n => (close n).bind_left _))
      (secure.trans (.of_close negligible (.of_forall fun n => (close n).symm.bind_left _)))⟩
  obtain ⟨d, Q, hypergraph, samplable, secure⟩ := h
  exact seeds (· ^ 1) pow_one samplable secure

end Stretches
end GoldreichFromLpn
