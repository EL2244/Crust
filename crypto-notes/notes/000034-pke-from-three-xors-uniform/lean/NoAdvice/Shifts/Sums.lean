import NoAdvice.Shifts.Rules
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SumsOfPseudorandomTables

/-! # Sums of pseudorandom tables

Independent tables that look uniform on subspaces have sums that look uniform on the sums of the subspaces. Of two masks
on one space, the one that looks uniform hides the other. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
fold_notions

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X A L B : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (L a)] [∀ a, Finite (L a)] [∀ a, Coded (B a)]

/-- Each table v looks uniform on its space W, beside what else is seen of its key. Then the sums along the fibres of g
look uniform on the sums V of the spaces. -/
theorem secure_fiberSum {K K' : ∀ a, A a → Type} [∀ a i, Coded (K a i)] [∀ a i, Finite (K a i)]
    [∀ a i, Nonempty (K a i)] [∀ a i, Coded (K' a i)] [∀ a i, Finite (K' a i)] [∀ a i, Nonempty (K' a i)]
    [dec : ∀ a, DecidableEq (L a)] {W : ∀ a, A a → Keys.Sub (X a)} {V : ∀ a, L a → Keys.Sub (X a)} (g : ∀ a, A a → L a)
    (v : ∀ a i, K a i → Table (X a)) (w : ∀ a i, K a i → B a) (w' : ∀ a i, K' a i → B a)
    (spaces : ∀ a l, V a l = ⨆ (i) (_ : g a i = l), W a i)
    (h : Secure (ext e A) (fun p => law fun k => (v p.1 p.2 k, w p.1 p.2 k))
      fun p => law fun q : W p.1 p.2 × K' p.1 p.2 => ((q.1 : Table (X p.1)), w' p.1 p.2 q.2))
    (hZ : Unif.Listed e fun a => X a → F2) (hL : Unif.Listed e L := by ptime) (hg : PTime e g := by ptime)
    (hK : Coins (ext e A) fun p => K p.1 p.2 := by ptime)
    (hK' : Coins (ext e A) fun p => W p.1 p.2 × K' p.1 p.2 := by ptime)
    (hv : PTime (ext (ext e A) fun p => K p.1 p.2) fun q => (v q.1.1 q.1.2 q.2, w q.1.1 q.1.2 q.2) := by ptime)
    (hw' : PTime (ext (ext e A) fun p => K' p.1 p.2) fun q => w' q.1.1 q.1.2 q.2 := by ptime) :
    Secure e (fun a => law fun k : ∀ i, K a i => (fun l => ∑ i with g a i = l, v a i (k i), fun i => w a i (k i)))
      fun a => law fun p : (∀ l, V a l) × ∀ i, K' a i => (fun l => (p.1 l : Table (X a)), fun i => w' a i (p.2 i)) := by
  obtain rfl := funext₂ spaces
  obtain rfl : dec = fun _ _ _ => propDecidable _ := Subsingleton.elim ..
  have hA := hg.listed
  refine ((Secure.pi (fun a i k => (v a i k, w a i k))
    (fun a i (q : W a i × K' a i) => ((q.1 : Table (X a)), w' a i q.2)) h hA hK hK' hv).map
    fun a y => (fun l => ∑ i with g a i = l, (y i).1, fun i => (y i).2)).congr (fun _ => rfl) fun a => ?_
  rw [law_map, ← law_equiv (Equiv.arrowProdEquivProdArrow _ (fun i => W a i) (K' a)).symm, law_prod', law_prod']
  exact Law.bind_congr _ fun k => law_comp_congr (law_fiberSum (g a) (W a)).symm fun u => (u, fun i => w' a i (k i))

/-- Two masks lie in one space. Mask t + 1 looks uniform beside its view w, and the view of each looks like w'. Then
their sum looks uniform beside both views. -/
theorem secure_two_masks {K : α → F2 → Type} [∀ a i, Coded (K a i)] [∀ a i, Finite (K a i)] [∀ a i, Nonempty (K a i)]
    {W : ∀ a, F2 → Keys.Sub (X a)} {V : ∀ a, Keys.Sub (X a)} (m : ∀ a i, K a i → Table (X a))
    (w w' : ∀ a i, K a i → B a) (t : α → F2) (same : ∀ a i, W a i = V a) (mem : ∀ a i k, m a i k ∈ W a i)
    (h : Secure (ext e fun _ => F2) (fun p => law fun k => ((t p.1 + p.2) • m p.1 p.2 k, w p.1 p.2 k))
      fun p => law fun q : W p.1 p.2 × K p.1 p.2 => ((t p.1 + p.2) • (q.1 : Table (X p.1)), w' p.1 p.2 q.2))
    (hZ : Unif.Listed e fun a => X a → F2 := by ptime) (ht : PTime e t := by ptime)
    (hV : Coins e fun a => V a := by ptime) (hK : Coins (ext e fun _ => F2) fun p => K p.1 p.2 := by ptime)
    (hm : PTime (ext (ext e fun _ => F2) fun p => K p.1 p.2) fun q => m q.1.1 q.1.2 q.2 := by ptime)
    (hw : PTime (ext (ext e fun _ => F2) fun p => K p.1 p.2) fun q => w q.1.1 q.1.2 q.2 := by ptime)
    (hw' : PTime (ext (ext e fun _ => F2) fun p => K p.1 p.2) fun q => w' q.1.1 q.1.2 q.2 := by ptime) :
    Secure e (fun a => law fun k : ∀ i, K a i => (∑ i, m a i (k i), fun i => w a i (k i)))
      fun a => law fun q : V a × ∀ i, K a i => ((q.1 : Table (X a)), fun i => w' a i (q.2 i)) := by
  obtain rfl : W = fun a _ => V a := funext₂ same
  let Φ (a) (y z : B a) (i : F2) : B a := if i = t a then y else z
  have live := (h.pull (e' := e) fun a => ⟨a, t a + 1⟩).step
    (fun a (k : K a (t a)) y => (m a _ k + y.1, Φ a (w a _ k) y.2)) (hΦ := by unfold Φ; ptime)
  have dead := (h.pull (e' := e) fun a => ⟨a, t a⟩).step
    (fun a (q : V a × K a (t a + 1)) y => ((q.1 : Table (X a)), Φ a y.2 (w' a _ q.2))) (hΦ := by unfold Φ; ptime)
  have sum (a) (φ : F2 → Table (X a)) : ∑ i, φ i = φ (t a) + φ (t a + 1) := by
    rcases F2.eq_zero_or_one (t a) with eq | eq <;> rw [eq]
    exacts [F2.sum_univ φ, (F2.sum_univ φ).trans (add_comm _ _)]
  have pair (a) (φ : F2 → B a) : φ = Φ a (φ (t a)) (φ (t a + 1)) := funext fun i => by
    rcases F2.eq_zero_or_one (t a) with eq | eq <;> rcases F2.eq_zero_or_one i with rfl | rfl <;>
      simp only [Φ, eq] <;> rfl
  simp only [← add_assoc, ZModModule.add_self, zero_add, one_smul] at live
  refine (live.congr (fun a => ?_) fun _ => rfl).trans (dead.congr (fun a => ?_) fun a => ?_)
  · rw [← law_comp (law_pair_bit (C := K a) (t a))]
    exact law_congr fun k => Prod.ext (sum a fun i => m a i (k i)) (pair ..)
  · rw [← law_equiv (Equiv.prodComm (K a (t a)) (V a × K a (t a + 1)))]
    exact law_prod_congr fun k => law_comp_fst (fun _ => law_add_left (⟨m a _ k, mem a _ k⟩ : V a))
      fun q : V a × K a (t a + 1) => ((q.1 : Table (X a)), Φ a (w a _ k) (w' a _ q.2))
  · rw [← law_equiv (Equiv.prodAssoc ..).symm]
    refine law_prod_congr fun v => ?_
    let Y (k : K a (t a) × K a (t a + 1)) := ((v : Table (X a)), Φ a (w' a _ k.1) (w' a _ k.2))
    refine Eq.trans (b := law Y) (law_eq_of_unif _ (law_pair_bit (C := K a) (t a)) fun k => ?_)
      (Eq.trans (b := law fun k : _ × _ => Y (k.2, k.1)) (law_eq_of_swap fun _ => rfl) (law_prod_congr fun k => ?_))
    · exact Prod.ext rfl (pair a fun i => w' a i (k i))
    · exact (law_snd (Ξ := V a) fun k' => Y (k', k)).symm

end NoAdvice.Shifts
