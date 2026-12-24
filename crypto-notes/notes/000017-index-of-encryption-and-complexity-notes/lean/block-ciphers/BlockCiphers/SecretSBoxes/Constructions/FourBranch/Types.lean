import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! The types, points and values of the sample system for the network with four branches. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)
variable {n u : ℕ}

abbrev GI (n : ℕ) : Type := Fin 2 × Fin 2 × Fin n
def gm (e : Fin 2) : Fin 5 := if e = 0 then 1 else 3
def gi0 (s : Fin 2) : Fin 4 := if s = 0 then 0 else 2
def gi1 (s : Fin 2) : Fin 4 := if s = 0 then 1 else 3
theorem gn_ss (s : Fin 2) : s + 1 + 1 = s := by decide +revert
section
variable (L N : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u)
def gnF (r : Fin 5) (s : Fin 2) (y : Rw n u) : Rw n u := mx (L r s) fun i => S r s i (y i)
def gnA (s e : Fin 2) (p : GI n → V u) : Rw n u := (fun i => p (e, 1, i)) + gnF L S (ge e) s fun i => p (e, 0, i)
def gnZ (s : Fin 2) (p : GI n → V u) : Rw n u := ∑ e, gnF L S (gm e) (s + e) (gnA L S s e p)
def gnψ (j : GJ n) (p : GI n → V u) : V u := mx (N (gm j.2.1) (j.1 + j.2.1)) (gnZ L S j.1 p) j.2.2.1
def gnP (s : Fin 2) (t : Bk 4 n u × Bk 4 n u) : GI n → V u := fun ι =>
  if ι.1 = 0 then t.1 (if ι.2.1 = 0 then gi0 s else gi1 s) ι.2.2 else t.2 (if ι.2.1 = 0 then gi1 (s + 1) else gi0 s) ι.2.2
def gnCut (t : Bk 4 n u × Bk 4 n u) (j : GJ n) : (GI n → V u) × V u :=
  (gnP j.1 t, mx (N (gm j.2.1) (j.1 + j.2.1)) (t.1 (gi0 (j.1 + 1)) + t.2 (gi1 j.1)) j.2.2.1)
def gnPos (j : GJ n) : GI n × GI n := ((j.2.1, 1, j.2.2.1), (j.2.1, 0, j.2.2.2))
def gnFam : SampleSystem {S : GK n u // GP S} (Bk 4 n u) (Bk 4 n u × Bk 4 n u) (GJ n) (GI n) u u :=
  ⟨fun S x => (x, gf L S.1 x), gnCut N, fun S => gnψ L N S.1, gnPos⟩
variable (x : Bk 4 n u)
def ga2 (s : Fin 2) : Rw n u := x (gi1 s) + gnF L S 0 s (x (gi0 s))
def ga3 (s : Fin 2) : Rw n u := x (gi0 (s + 1)) + gnF L S 1 s (ga2 L S x s)
def ga4 (s : Fin 2) : Rw n u := ga2 L S x (s + 1) + gnF L S 2 s (ga3 L S x s)
def ga5 (s : Fin 2) : Rw n u := ga3 L S x (s + 1) + gnF L S 3 s (ga4 L S x s)
def ga6 (s : Fin 2) : Rw n u := ga4 L S x (s + 1) + gnF L S 4 s (ga5 L S x s)
def gnS (x : Bk 4 n u) (r : Fin 5) : Bk 4 n u := fun b =>
  if b = 0 then x 1 + gnF L S r 0 (x 0) else if b = 1 then x 2 else if b = 2 then x 3 + gnF L S r 1 (x 2) else x 0
theorem gn_f5 {α : Type} (f : α → Fin 5 → α) (x : α) : Fin.foldl 5 f x = f (f (f (f (f x 0) 1) 2) 3) 4 := by
  simp only [Fin.foldl_succ_last, Fin.foldl_zero]
  rfl
theorem gn_s0 (r : Fin 5) : ∀ s : Fin 2, gnS L S x r (gi0 s) = x (gi1 s) + gnF L S r s (x (gi0 s)) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
theorem gn_s1 (r : Fin 5) : ∀ s : Fin 2, gnS L S x r (gi1 s) = x (gi0 (s + 1)) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
theorem gn_y (s : Fin 2) : gf L S x (gi0 s) = ga6 L S x s ∧ gf L S x (gi1 s) = ga5 L S x (s + 1) := by
  have e : gf L S x = Fin.foldl 5 (gnS L S) x := rfl
  rw [e, gn_f5]
  simp only [gn_s0, gn_s1, ga6, ga5, ga4, ga3, ga2, and_self]
theorem gn_A0 (s : Fin 2) : gnA L S s 0 (gnP s (x, gf L S x)) = ga2 L S x s := rfl
theorem gn_A1 (s : Fin 2) : gnA L S s 1 (gnP s (x, gf L S x)) = ga4 L S x (s + 1) := by
  show gf L S x (gi0 s) + gnF L S 4 s (gf L S x (gi1 (s + 1))) = _
  rw [(gn_y L S x s).1, (gn_y L S x (s + 1)).2, gn_ss, ga6, add_add_cancel_right]
theorem gn_val (j : GJ n) : (gnCut N (x, gf L S x) j).2 = gnψ L N S j (gnCut N (x, gf L S x) j).1 := by
  refine congrArg (fun z => mx (N (gm j.2.1) (j.1 + j.2.1)) z j.2.2.1) ?_
  show x (gi0 (j.1 + 1)) + gf L S x (gi1 j.1) = gnZ L S j.1 (gnP j.1 (x, gf L S x))
  rw [gnZ, Fin.sum_univ_two, gn_A0, gn_A1, (gn_y L S x j.1).2, ga5, gn_ss, ga3, add_assoc, add_add_cancel_left, add_zero]
  rfl
end
variable {L N : Fin 5 → Fin 2 → LinearLayer n u} {S : GK n u}
theorem gn_Finj (hL : ∀ r s, IsInvertible (L r s)) (hS : GP S) (r : Fin 5) (s : Fin 2) : Function.Injective (gnF L S r s) := fun y y' e =>
  funext fun i => hS r s i (congrFun (hL r s (fun i => S r s i (y i)) (fun i => S r s i (y' i)) e) i)
theorem gn_bij (hL : ∀ r s, IsInvertible (L r s)) (hS : GP S) (s : Fin 2) : Function.Bijective fun x : Bk 4 n u => gnP s (x, gf L S x) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩
  · have e0 : x (gi0 s) = y (gi0 s) := funext fun i => congrFun e (0, 0, i)
    have e1 : x (gi1 s) = y (gi1 s) := funext fun i => congrFun e (0, 1, i)
    have e5 : gf L S x (gi1 (s + 1)) = gf L S y (gi1 (s + 1)) := funext fun i => congrFun e (1, 0, i)
    rw [(gn_y L S x _).2, (gn_y L S y _).2, gn_ss] at e5
    have f := gn_Finj hL hS
    have a2 : ga2 L S x s = ga2 L S y s := by rw [ga2, ga2, e0, e1]
    have a4 : ga4 L S x (s + 1) = ga4 L S y (s + 1) := by
      rw [← gn_A1, ← gn_A1]; exact congrArg (gnA L S s 1) e
    rw [ga4, ga4, gn_ss, a2] at a4
    have a3 := f _ _ (add_left_cancel a4)
    have a3' := a3
    rw [ga3, ga3, gn_ss, e0] at a3'
    have b2 := f _ _ (add_left_cancel a3')
    rw [ga5, ga5, a3] at e5
    have b4 := f _ _ (add_left_cancel e5)
    rw [ga4, ga4, b2] at b4
    have b3 := f _ _ (add_left_cancel b4)
    rw [ga3, ga3, a2] at b3
    have c0 := add_right_cancel b3
    rw [ga2, ga2, c0] at b2
    have c1 := add_right_cancel b2
    funext b
    rcases (by decide : ∀ (s : Fin 2) (b : Fin 4), b = gi0 s ∨ b = gi1 s ∨ b = gi0 (s + 1) ∨ b = gi1 (s + 1)) s b with h | h | h | h <;> rw [h] <;> assumption
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun (α := GI n), Fintype.card_prod, Fintype.card_prod, ← pow_mul]
    simp only [Fintype.card_fin]
    congr 1; omega
theorem gn_same (hL : ∀ r s, IsInvertible (L r s)) (hS : GP S) {T : GK n u} (h : gf L T = gf L S) (j : GJ n) (p : GI n → V u) : gnψ L N T j p = gnψ L N S j p := by
  obtain ⟨x, rfl⟩ := (gn_bij hL hS j.1).2 p
  have a := gn_val L N T x j
  rw [h] at a
  exact a.symm.trans (gn_val L N S x j)

theorem gn_split (li : LinearLayerStep) (hN : ∀ r s x, mx (N r s) (mx (L r s) x) = x) (s e : Fin 2) (l j : Fin n) (p : GI n → V u) :
    gnψ L N S (s, e, l, j) p = S (gm e) (s + e) l (gnA L S s e p l) +
      mx (N (gm e) (s + e)) (gnF L S (gm (e + 1)) (s + (e + 1)) (gnA L S s (e + 1) p)) l := by
  have z : gnZ L S s p = gnF L S (gm e) (s + e) (gnA L S s e p) + gnF L S (gm (e + 1)) (s + (e + 1)) (gnA L S s (e + 1) p) := by
    rw [gnZ, Fin.sum_univ_two]
    revert e
    exact Fin.forall_fin_two.2 ⟨rfl, add_comm _ _⟩
  show mx _ (gnZ L S s p) l = _
  rw [z, li.add]
  exact congrArg (· + _) (congrFun (hN _ _ _) l)
theorem gn_other (s e : Fin 2) (l j : Fin n) (a : E2 u) (p : GI n → V u) : gnA L S s (e + 1) (pt (gnPos (s, e, l, j)) a p) = gnA L S s (e + 1) p := by
  have ne : e + 1 ≠ e := by decide +revert
  have h (b : Fin 2) : (fun i => pt (gnPos (s, e, l, j)) a p (e + 1, b, i)) = fun i => p (e + 1, b, i) := funext fun i =>
    (ite_eq_right fun h => ne (congrArg Prod.fst h)).trans (ite_eq_right fun h => ne (congrArg Prod.fst h))
  rw [gnA, h, h, gnA]
theorem gn_own (li : LinearLayerStep) (s e : Fin 2) (l j : Fin n) (a : E2 u) (p : GI n → V u) : gnA L S s e (pt (gnPos (s, e, l, j)) a p) l =
    a.1 + blk (L (ge e) s) l j (S (ge e) s j a.2) + ∑ i ∈ univ.erase j, blk (L (ge e) s) l i (S (ge e) s i (p (e, 0, i))) := by
  have h1 : pt (gnPos (s, e, l, j)) a p (e, 1, l) = a.1 := ite_eq_left rfl
  have n0 (i : Fin n) : ((e, 0, i) : GI n) ≠ (gnPos (s, e, l, j)).1 := fun h => absurd (show (0 : Fin 2) = 1 from congrArg (·.2.1) h) (by decide)
  have h2 : pt (gnPos (s, e, l, j)) a p (e, 0, j) = a.2 := (ite_eq_right (n0 j)).trans (ite_eq_left rfl)
  show pt (gnPos (s, e, l, j)) a p (e, 1, l) + mx _ _ l = _
  rw [li.sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  dsimp only
  rw [h1, h2, add_assoc]
  refine congrArg (fun z => _ + (_ + z)) (Finset.sum_congr rfl fun i hi => ?_)
  have h3 : pt (gnPos (s, e, l, j)) a p (e, 0, i) = p (e, 0, i) :=
    (ite_eq_right (n0 i)).trans (ite_eq_right fun h => (Finset.mem_erase.1 hi).1 (congrArg (·.2.2) h))
  rw [h3]
theorem gn_iff (li : LinearLayerStep) (hN : ∀ r s x, mx (N r s) (mx (L r s) x) = x) (k : {S : GK n u // GP S}) (ι : Sw (GJ n) u) (p : GI n → V u) :
    (gnFam L N).at k ι.1 ι.2.1 p = (gnFam L N).at k ι.1 ι.2.2 p ↔ gc L k.1 ι = 0 := by
  obtain ⟨⟨s, e, l, j⟩, a, a'⟩ := ι
  show gnψ L N k.1 (s, e, l, j) (pt (gnPos (s, e, l, j)) a p) = gnψ L N k.1 (s, e, l, j) (pt (gnPos (s, e, l, j)) a' p) ↔ _
  rw [gn_split li hN, gn_split li hN, gn_other, gn_other, add_left_inj, gn_own li, gn_own li, (k.2 _ _ _).eq_iff, add_left_inj]
  unfold gc
  refine ⟨fun h => ite_eq_left h, fun h => ?_⟩
  by_contra c
  exact absurd ((ite_eq_right c).symm.trans h) (by decide)
theorem gn_c (li : LinearLayerStep) (hN : ∀ r s x, mx (N r s) (mx (L r s) x) = x) (k : {S : GK n u // GP S}) : (gnFam L N).c k = gc L k.1 := by
  funext ι
  rcases F2.eq_zero_or_one (gc L k.1 ι) with h | h
  · rw [h]; exact ite_eq_left fun p => (gn_iff li hN k ι p).2 h
  · rw [h]
    refine ite_eq_right fun a => ?_
    have := (gn_iff li hN k ι 0).1 (a 0)
    rw [h] at this
    exact absurd this (by decide)

def gnW (L : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (s e : Fin 2) (j : Fin n) (ι : GI n) (v : V u) : V u :=
  if ι.1 = e then (if ι.2.1 = 0 then blk (L (ge e) s) j ι.2.2 (S (ge e) s ι.2.2 v) else if ι.2.2 = j then v else 0) else 0
theorem gn_W (li : LinearLayerStep) (s e : Fin 2) (j : Fin n) (p : GI n → V u) : ∑ ι, gnW L S s e j ι (p ι) = gnA L S s e p j := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single e (fun b _ ne => Finset.sum_eq_zero fun y _ => ite_eq_right ne) fun h => absurd (Finset.mem_univ _) h).trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm]
  show _ = p (e, 1, j) + mx _ _ j
  rw [li.sum]
  have one (b : Fin n) (v : V u) : gnW L S s e j (e, 1, b) v = if b = j then v else 0 := (ite_eq_left rfl).trans (ite_eq_right (show ¬(1 : Fin 2) = 0 by decide))
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => (ite_eq_left rfl).trans (ite_eq_left rfl))
  exact (Finset.sum_eq_single j (fun b _ ne => (one b _).trans (ite_eq_right ne)) fun h => absurd (Finset.mem_univ _) h).trans ((one j _).trans (ite_eq_left rfl))
theorem gn_form (li : LinearLayerStep) (fo : SumOfProductsStep) {κ : ℕ} (h0 : 0 < n) (hκ : n ≤ 2 ^ κ) (j : GJ n) (b : Fin u) :
    IsSumOfProducts (fun (k : {S : GK n u // GP S}) p => gnψ L N k.1 j p b) (4 * n) (κ + (1 + κ) + u * (2 + κ + 1) + u) 0 := by
  have : Nonempty (GI n) := ⟨(0, 0, ⟨0, h0⟩)⟩
  have cI : Fintype.card (GI n) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_prod]; simp only [Fintype.card_fin]; omega
  have f := fo {S : GK n u // GP S} (GI n) (Fin u) (Fin n × Fin 2 × Fin n) u (2 + κ) (κ + (1 + κ))
    (fun k η v => blk (N (gm j.2.1) (j.1 + j.2.1)) j.2.2.1 η.1 (blk (L (gm η.2.1) (j.1 + η.2.1)) η.1 η.2.2 (k.1 (gm η.2.1) (j.1 + η.2.1) η.2.2 v)) b)
    (fun k η => gnW L k.1 j.1 η.2.1 η.2.2) (by rw [cI]; exact pbm (show 4 ≤ 2 ^ 2 from le_rfl) hκ)
    (by rw [Fintype.card_prod, Fintype.card_prod]; simp only [Fintype.card_fin]; exact pbm hκ (pbm (show 2 ≤ 2 ^ 1 from le_rfl) hκ))
  rw [cI, Fintype.card_fin] at f
  obtain ⟨I, i1, lo, ptr, T, a1, a2, a3, a4⟩ := f
  refine ⟨I, i1, lo, ptr, T, a1, a2, a3, fun k p => Eq.trans (Eq.symm ?_) (a4 k p)⟩
  simp only [gn_W li]
  rw [gnψ, li.sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z : gnZ L k.1 j.1 p i = ∑ y : Fin 2 × Fin n, blk (L (gm y.1) (j.1 + y.1)) i y.2 (k.1 (gm y.1) (j.1 + y.1) y.2 (gnA L k.1 j.1 y.1 p y.2)) := by
    rw [gnZ, Finset.sum_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => li.sum _ _ _
  have m := map_sum (AddMonoidHom.mk' (blk (N (gm j.2.1) (j.1 + j.2.1)) j.2.2.1 i) (li.blk_add _ _ _))
    (fun y : Fin 2 × Fin n => blk (L (gm y.1) (j.1 + y.1)) i y.2 (k.1 (gm y.1) (j.1 + y.1) y.2 (gnA L k.1 j.1 y.1 p y.2))) univ
  rw [z]
  exact ((congrFun m b).trans (Finset.sum_apply _ _ _)).symm

end BlockCiphers.SecretSBoxes
