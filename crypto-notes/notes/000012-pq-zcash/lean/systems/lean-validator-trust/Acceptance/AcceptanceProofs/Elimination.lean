import Validator.ValidatorProofs.LeafBasis
/-! V's elimination succeeds at every theta of full degree. -/
open Finset Polynomial Module
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.SealProver
def gaussN (n : ℕ) (c : V) : V := Id.run do
  let mut a := c.extract 0 128
  let mut o := XB
  for k in [0:n] do
    let p := ((List.range' k (128 - k)).find? fun p => a[p]!.bit k).getD k
    a := a.swapIfInBounds p k; o := o.swapIfInBounds p k
    let x := a[k]!; let y := o[k]!
    for i in [0:n] do
      if i ≠ k ∧ a[i]!.bit k then a := a.modify i (· + x); o := o.modify i (· + y)
  return o
def g1 (k : ℕ) (x y : F) (s : V × V) (i : ℕ) : V × V := if i ≠ k ∧ s.1[i]!.bit k then (s.1.modify i (· + x), s.2.modify i (· + y)) else s
def piv (a : V) (k : ℕ) : ℕ := ((List.range' k (128 - k)).find? fun p => a[p]!.bit k).getD k
def g2 (n : ℕ) (s : V × V) (k : ℕ) : V × V :=
  let a := s.1.swapIfInBounds (piv s.1 k) k; let o := s.2.swapIfInBounds (piv s.1 k) k; (List.range n).foldl (g1 k a[k]! o[k]!) (a, o)
theorem for_eq {σ : Type} (n) (s : σ) {f : ℕ → σ → Id (ForInStep σ)} (g : σ → ℕ → σ) (h : ∀ i s, f i s = pure (.yield (g s i))) :
    forIn [0:n] s f = pure ((List.range n).foldl g s) := by
  rw [show f = fun i s => pure (.yield (g s i)) from funext₂ h]; simp [List.range_eq_range']
theorem gaussN_eq (n) (c : V) : gaussN n c = ((List.range n).foldl (g2 n) (c.extract 0 128, XB)).2 := by
  unfold gaussN
  dsimp only
  rw [for_eq n _ (g2 n) fun k s => ?_]; · rfl
  rw [for_eq n _ (g1 k (s.1.swapIfInBounds (piv s.1 k) k)[k]! (s.2.swapIfInBounds (piv s.1 k) k)[k]!) fun i s => ?_]; · rfl
  unfold g1; split <;> rfl
theorem gauss_eq (c : V) : gauss c = gaussN 128 c := by delta gauss gaussN; rfl
theorem mod_get (a : V) (f) {n i} (h : i < a.size) : (a.modify n f)[i]! = if n = i then f a[i]! else a[i]! := by
  simp [getElem!_pos, h, Array.getElem_modify]
theorem swap_get {a : V} {p k i} (s : a.size = 128) (u : p < 128) (v : k < 128) (h : i < 128) : (a.swapIfInBounds p k)[i]! = a[Equiv.swap p k i]! := by
  rw [Array.swapIfInBounds, dif_pos (by omega), dif_pos (by omega), getElem!_pos _ _ (by simpa [s]), Array.getElem_swap, Equiv.swap_apply_def]
  split_ifs <;> rw [getElem!_pos]
theorem inner (k x y) (a o : V) : ∀ n, let r := (List.range n).foldl (g1 k x y) (a, o); r.1.size = a.size ∧ r.2.size = o.size ∧ ∀ i < a.size, i < o.size →
    r.1[i]! = a[i]! + (if i < n ∧ i ≠ k ∧ a[i]!.bit k then x else 0) ∧ r.2[i]! = o[i]! + if i < n ∧ i ≠ k ∧ a[i]!.bit k then y else 0
  | 0 => ⟨rfl, rfl, by simp⟩
  | n + 1 => by
    obtain ⟨u, v, w⟩ := inner k x y a o n
    rw [List.range_succ, List.foldl_append]
    generalize (List.range n).foldl _ _ = r at u v w
    simp only [List.foldl_cons, List.foldl_nil, g1]
    split_ifs with c
    · refine ⟨by simpa, by simpa, fun i l m => ?_⟩
      rw [mod_get _ _ (u ▸ l), mod_get _ _ (v ▸ m), (w i l m).1, (w i l m).2]
      by_cases e : n = i
      · subst e; rw [(w n l m).1] at c; simp_all
      · simp [e, show i < n + 1 ↔ i < n by omega]
    · refine ⟨u, v, fun i l m => ?_⟩
      rw [(w i l m).1, (w i l m).2]
      by_cases e : n = i
      · subst e; rw [(w n l m).1] at c; simp_all
      · simp [show i < n + 1 ↔ i < n by omega]
variable (L : F →ₗ[F2] F)
def Inv (s : V × V) (k : ℕ) : Prop := (s.1.size = 128 ∧ s.2.size = 128) ∧ (∀ i < 128, L s.2[i]! = s.1[i]! ∧ ∀ j < k, s.1[i]!.bit j = decide (i = j)) ∧
  ∀ φ : F →ₗ[F2] F2, (∀ i < 128, φ s.1[i]! = 0) → φ = 0
theorem co_eq (j : Fin 128) (a : F) : xB.coord j a = b2 (a.bit j) := xB_repr a j
theorem Inv.piv {s k} (h : Inv L s k) (l : k < 128) : k ≤ piv s.1 k ∧ piv s.1 k < 128 ∧ s.1[piv s.1 k]!.bit k := by
  unfold SealProver.piv
  cases e : List.find? _ _ with
  | some p => have := List.mem_range'_1.1 (List.mem_of_find?_eq_some e); exact ⟨this.1, by simp only [Option.getD_some]; omega, List.find?_some (p := fun p : ℕ => s.1[p]!.bit k) e⟩
  | none =>
    have := LinearMap.congr_fun (h.2.2 (xB.coord ⟨k, l⟩ - ∑ j : Fin k, b2 (s.1[j.1]!.bit k) • xB.coord ⟨j, j.2.trans l⟩) fun i m => ?_) (F.xb k)
    · simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, co_eq, F.bit_xb _ l, fun j : Fin k => decide_eq_false j.2.ne'] at this
      simp [b2] at this
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, co_eq, fun j : Fin k => (h.2.1 i m).2 j j.2]
    by_cases c : i < k
    · rw [sum_eq_single ⟨i, c⟩ (fun j _ n => by rw [decide_eq_false fun x => n (Fin.ext x.symm)]; simp [b2]) (by simp)]; simp [b2]
    · rw [sum_eq_zero fun j _ => by rw [decide_eq_false (by omega)]; simp [b2],
        Bool.eq_false_iff.2 (List.find?_eq_none.1 e i (List.mem_range'_1.2 (by omega)))]; rfl
theorem Inv.step {s k} (h : Inv L s k) (l : k < 128) : Inv L (g2 128 s k) (k + 1) := by
  obtain ⟨p1, p2, p3⟩ := h.piv L l
  obtain ⟨⟨s1, s2⟩, a, b⟩ := h
  have z := inner k (s.1.swapIfInBounds (SealProver.piv s.1 k) k)[k]! (s.2.swapIfInBounds (SealProver.piv s.1 k) k)[k]! (s.1.swapIfInBounds (SealProver.piv s.1 k) k) (s.2.swapIfInBounds (SealProver.piv s.1 k) k) 128
  rw [← g2] at z
  generalize g2 128 s k = r, SealProver.piv s.1 k = p at *
  simp only [Array.size_swapIfInBounds, s1, s2, swap_get s1 p2 l l, swap_get s2 p2 l l, Equiv.swap_apply_right] at z
  obtain ⟨u, v, w⟩ := z
  have σ : ∀ i < 128, Equiv.swap p k i < 128 := fun i m => by rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have w := fun i m => swap_get s1 p2 l m ▸ swap_get s2 p2 l m ▸ w i m m
  refine ⟨⟨u, v⟩, fun i m => ⟨?_, fun j n => ?_⟩, fun φ e => b φ fun i m => ?_⟩
  · rw [(w i m).1, (w i m).2, map_add, (a _ (σ i m)).1]; split_ifs; exacts [by rw [(a p p2).1], by rw [map_zero]]
  · rw [(w i m).1, F.bit_add, apply_ite (F.bit · j), F.bit_zero]
    by_cases c : j = k
    · subst c
      by_cases d : i = j
      · simp [d, p3]
      · cases x : s.1[Equiv.swap p j i]!.bit j <;> simp [d, p3, m, x]
    · rw [(a _ (σ i m)).2 j (by omega), (a p p2).2 j (by omega), decide_eq_false (by omega : ¬ p = j), ite_self, Bool.xor_false, Equiv.swap_apply_def]
      split_ifs <;> simp <;> omega
  · have x := e k l
    have y := e _ (σ i m)
    rw [(w _ l).1, if_neg (by simp), add_zero, Equiv.swap_apply_right] at x
    rwa [(w _ (σ i m)).1, Equiv.swap_apply_self, map_add, apply_ite φ, x, map_zero, ite_self, add_zero] at y
theorem Inv.all {s} (h : Inv L s 0) : ∀ k ≤ 128, Inv L ((List.range k).foldl (g2 128) s) k
  | 0, _ => h
  | k + 1, l => by rw [List.range_succ, List.foldl_append]; exact (all h k (by omega)).step L l
attribute [local irreducible] Xt gauss mkLin appLin XB
theorem inv_of {n : Cn} (t : (minpoly F2 n.th).natDegree = finrank F2 F) : n.inv := by
  have x : ∀ i < 128, ((Xt n.th 1 7).extract 0 128)[i]! = linL (Xt n.th 1 7) (F.xb i) := fun i m => by
    rw [linL_apply, linMap_xb _ m, Array.extract_eq_self_of_le (by simp)]
  have inj : Function.Injective (linL (Xt n.th 1 7)) := (injective_iff_map_eq_zero _).2 fun a e => F.ext_bit fun i m => by
    rw [linL_apply, ← aeval_nv n.th a (g := X) fun i l => by rw [Xt_get _ _ l, one_mul, comp_X], comp_X] at e
    have := rep_eq t (nov_deg 128 fun i => b2 (a.bit i))
    rw [← nvP, e, ← map_zero (aeval (R := F2) n.th), rep_eq t (g := 0) (WithBot.bot_lt_coe _)] at this
    have := congrArg (cf F2 i) this
    rw [map_zero, nvP, cf_sum, if_pos m] at this
    exact (b2_inj (this.symm.trans rfl : _ = b2 false)).trans (F.bit_zero i).symm
  have := Inv.all (linL (Xt n.th 1 7)) (s := ((Xt n.th 1 7).extract 0 128, XB)) ⟨⟨by simp, by unfold XB; simp⟩, fun i m => ⟨by rw [x i m, XB_get m], nofun⟩, fun φ e =>
    LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.1 inj y
      exact LinearMap.congr_fun (xB.ext (f₁ := φ ∘ₗ linL _) (f₂ := 0) fun i => by rw [xB_apply, LinearMap.comp_apply, ← x i i.2, e i i.2]; rfl) y⟩ 128 le_rfl
  refine List.all_eq_true.2 fun b m => beq_iff_eq.2 ?_
  rw [List.mem_range] at m
  rw [appLin_eq, ← linL_apply, gauss_eq, gaussN_eq, (this.2.1 b m).1, XB_get m]
  exact F.ext_bit fun j l => by rw [(this.2.1 b m).2 j l, F.bit_xb _ m]
end ByteValidator.SealProver
