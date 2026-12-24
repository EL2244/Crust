import Foundations.PolyTime.Program.Tests

/-! Builds uniform programs over F2 that track a state updated step by step from bits of the input
(`UProg.fold_bit`), and for weighted sums and counts of bits computed by uniform programs. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Coded (ι a)]
variable {S T n : α → ℕ} {Q : α → Type} [∀ a, Coded (Q a)]

/-! ## A finite-state computation as a graph
The value at the node `some (i, q)` indicates whether the state after step `i` equals `q`; the output is
the node `none`. -/
section Graph
variable {Q : Type} {n : ℕ}

/-- How many steps precede the computation of a node. -/
private def stage (v : Option (Fin n × Q)) : ℕ := v.elim n fun v => v.1

/-- The coefficients by which the value of `ψ` at the state after `i` steps is obtained from the nodes. -/
private def readout (q₀ : Q) (i : ℕ) (ψ : Q → F2) (o : Option (Option (Fin n × Q))) : F2 :=
  o.elim (if i = 0 then ψ q₀ else 0) fun v => v.elim 0 fun v => if v.1 + 1 = i then ψ v.2 else 0

private theorem lowerSum_readout [Fintype Q] [DecidableEq Q] {st : ℕ → Q} {P : Option (Fin n × Q) → F2}
    (hP : ∀ i q, P (some (i, q)) = if st (i + 1) = q then 1 else 0) {i : ℕ} (hi : i ≤ n) (ψ : Q → F2) :
    lowerSum stage i (readout (st 0) i ψ) P = ψ (st i) := by
  rw [lowerSum, Finset.sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
  cases i with
  | zero => simp [readout]
  | succ i =>
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [readout, Fin.val_ne_of_ne hj]) (by simp)]
    simp [readout, stage, hP]
end Graph

private theorem PTime.stage (hn : PTime e n) {v : ∀ a, Option (Fin (n a) × Q a)} (hv : PTime e v) :
    PTime e fun a => stage (v a) := by
  unfold Unif.stage
  ptime
private theorem PTime.readout [∀ a, Finite (Q a)] (hn : PTime e n) {q₀ : ∀ a, Q a} {i : α → ℕ} {ψ : ∀ a, Q a → F2}
    (hq : PTime e q₀) (hi : PTime e i) (hψ : PTime e ψ) : PTime e fun a => readout (n := n a) (q₀ a) (i a) (ψ a) := by
  have := hψ.listed
  unfold Unif.readout
  ptime

variable (hX : Listed e fun a => Idx (X a))
include hX

section
variable [∀ a, Fintype (Q a)] (hQ : Listed e Q) {φ : ∀ a, Q a → F2} (hφ : PTime (ext e Q) fun p => φ p.1 p.2)
include hQ hφ
/-- At every step, the indicator of a new state is the sum of a function of the old state and a combination
of products, each of an indicator of an old state and a program. -/
private theorem UProg.fold_products [∀ a, DecidableEq (Q a)] {K : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)]
    {st : ∀ a, ℕ → X a → Q a} {q₀ : ∀ a, Q a} {D : ∀ a, Fin (n a) → Q a → Q a → F2}
    {B : ∀ a, Fin (n a) → K a → Q a → F2} {old : ∀ a, K a → Q a} {g : ∀ a, Fin (n a) × K a → X a → F2}
    (hn : PTime e n) (hq : PTime e q₀) (h0 : ∀ a x, st a 0 x = q₀ a) (hD : PTime e D) (hB : PTime e B)
    (hold : PTime e old) (hg : UProg (ext e fun a => Fin (n a) × K a) (fun p => g p.1 p.2) fun p => T p.1)
    (eq : ∀ a (i : Fin (n a)) q x, (if st a (i + 1) x = q then 1 else 0) =
      D a i q (st a i x) + ∑ k, B a i k q * ((if st a i x = old a k then 1 else 0) * g a (i, k) x)) :
    UProg e (fun a x => φ a (st a (n a) x))
      fun a => n a * Fintype.card (Q a) + 1 + n a * Fintype.card (K a) * T a := by
  have hK := hold.listed
  have table : PTime e φ := .lam hQ hφ
  let p (a) (v : Option (Fin (n a) × Q a)) (x : X a) : F2 :=
    v.elim (φ a (st a (n a) x)) fun v => if st a (v.1 + 1) x = v.2 then 1 else 0
  have read (a x) {i} (hi : i ≤ n a) (ψ) : lowerSum stage i (readout (q₀ a) i ψ) (p a · x) = ψ (st a i x) :=
    h0 a x ▸ lowerSum_readout (st := (st a · x)) (fun _ _ => rfl) hi ψ
  have all := UProg.graft (K := fun a => Fin (n a) × K a) (p := p) (rk := fun _ => stage)
    (lev := fun _ k => k.1) (S := fun a _ => T a)
    (d := fun a v => readout (q₀ a) (stage v) (v.elim (φ a) fun v => D a v.1 v.2))
    (c := fun a k => readout (q₀ a) k.1 fun r => if r = old a k.2 then 1 else 0)
    (B := fun a k v => v.elim 0 fun v => if k.1 = v.1 then B a k.1 k.2 v.2 else 0) hX
    (.lam (by ptime) (.stage (by ptime) .var)) (by ptime) (by ptime [PTime.readout, PTime.stage])
    (by ptime [PTime.readout]) (by ptime) hg fun a v x => by
      simp only [read a x (Fin.is_le' ..)]
      obtain _ | ⟨i, q⟩ := v
      · simpa [stage] using show p a none x = _ from (read a x le_rfl _).symm
      · rw [show stage (some (i, q)) = i from rfl, read a x i.is_le', Finset.sum_filter, Fintype.sum_prod_type,
          Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simpa [p] using eq a i q x
  exact (all.pull (fun a => ⟨a, none⟩) PTime.none.ptree_ext).mono fun a => by simp
theorem UProg.fold_bit {st : ∀ a, ℕ → X a → Q a} {δ : ∀ a, ℕ → Q a → F2 → Q a} {b : ∀ a, ℕ → X a → F2}
    {q₀ : ∀ a, Q a} (hn : PTime e n) (hq : PTime e q₀) (h0 : ∀ a x, st a 0 x = q₀ a)
    (hδ : PTime (ext e fun a => Fin (n a) × Q a × F2) fun p => δ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hb : UProg (ext e fun a => Fin (n a)) (fun p => b p.1 p.2) fun p => T p.1)
    (eq : ∀ a, ∀ i < n a, ∀ x, st a (i + 1) x = δ a i (st a i x) (b a i x)) :
    UProg e (fun a x => φ a (st a (n a) x)) fun a => n a * Fintype.card (Q a) * (T a + 1) + 1 := by
  classical
  let next (a) (p : Fin (n a) × Q a × F2) : Q a := δ a p.1 p.2.1 p.2.2
  have table : PTime e next := .lam (by ptime) hδ
  refine (fold_products hX hQ hφ (K := Q) (D := fun a i q r => if next a (i, r, 0) = q then 1 else 0)
    (B := fun a i r q => (if next a (i, r, 0) = q then 1 else 0) + if next a (i, r, 1) = q then 1 else 0)
    (old := fun _ r => r)
    (g := fun a k => b a k.1) hn hq h0 (by ptime) (by ptime) (by ptime)
    (hb.pull (fun p : Σ a, Fin (n a) × Q a => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.fst))
    fun a i q x => ?_).mono fun a => le_of_eq (by ring)
  simpa [eq a i i.2, next] using F2.apply_eq (fun c => if δ a i (st a i x) c = q then 1 else 0) (b a i x)
theorem UProg.weightedSum [∀ a, AddCommMonoid (Q a)] (hadd : PAdd e Q) {s : ∀ a, Finset (ι a)}
    {b : ∀ a, ι a → X a → F2} {w : ∀ a, ι a → Q a} (hs : PTime e s) (hw : PTime (ext e ι) fun p => w p.1 p.2)
    (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => b p.1.1 p.1.2) fun p => T p.1.1) :
    UProg e (fun a x => φ a (∑ i ∈ (s a).filter fun i => b a i x = 1, w a i))
      fun a => (s a).card * Fintype.card (Q a) * (T a + 1) + 1 := by
  have lt (p : Σ a, Fin (s a).card) : p.2.val < (sorted (s p.1)).length := by simp
  refine (fold_bit hX hQ hφ (n := fun a => (s a).card) (q₀ := fun _ => 0)
    (st := fun a i x => (((sorted (s a)).take i).map fun j => if b a j x = 1 then w a j else 0).sum)
    (δ := fun a i g c => g + (sorted (s a))[i]?.elim 0 fun j => if c = 1 then w a j else 0)
    (b := fun a i => (sorted (s a))[i]?.elim 0 (b a)) hs.card hadd.zero (fun _ _ => rfl) (by ptime)
    ((h.pull (fun p => ⟨⟨p.1, (sorted (s p.1))[p.2.val]'(lt p)⟩, mem_sorted.1 (List.getElem_mem _)⟩)
      (ptree_ext.node (hs.weaken.sorted.getElem (by ptime)))).congr fun p x => ?_) fun a i hi x => ?_).congr
    fun a x => ?_
  · simp
  · rw [List.take_add_one, List.getElem?_eq_getElem (lt ⟨a, i, hi⟩), List.map_append, List.sum_append]
    exact congrArg _ (add_zero _)
  · rw [← length_sorted, List.take_length, sum_map_sorted, Finset.sum_filter]
end
theorem UProg.count {s : ∀ a, Finset (ι a)} {b : ∀ a, ι a → X a → F2} {φ : α → ℕ → F2} (hs : PTime e s)
    (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => b p.1.1 p.1.2) fun p => T p.1.1)
    (hφ : PTime (ext e fun _ => ℕ) fun p => φ p.1 p.2) :
    UProg e (fun a x => φ a ((s a).filter fun i => b a i x = 1).card)
      fun a => (s a).card * ((s a).card + 1) * (T a + 1) + 1 := by
  refine ((weightedSum hX (Q := fun a => ZMod ((s a).card + 1)) (φ := fun a g => φ a g.val) (by ptime)
    (by ptime) (by ptime) (w := fun _ _ => 1) hs (by ptime) h).congr fun a x => ?_).mono fun a => by simp
  rw [Finset.sum_const, nsmul_one, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (Finset.card_filter_le _ _))]

end Pke.Unif
