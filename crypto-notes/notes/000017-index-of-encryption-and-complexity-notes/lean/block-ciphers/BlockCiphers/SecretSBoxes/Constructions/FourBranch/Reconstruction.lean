import BlockCiphers.SecretSBoxes.Constructions.FourBranch.Rounds

/-! The hidden bits and a few further samples determine a key of the network with four branches. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

section
variable {n u t : ℕ}
abbrev gr_I (n : ℕ) : Type := Fin 2 × Fin n
def gr_sg (y : gr_Q (gr_I n) u) : gr_Q (gr_I n) u := fun i => y (i.1 + 1, i.2)
def gr_G (L : Fin 5 → Fin 2 → LinearLayer n u) (r : Fin 5) (y : gr_Q (gr_I n) u) : gr_Q (gr_I n) u := fun i => mx (L r i.1) (fun j => y (i.1, j)) i.2
def gr_φ (x : Bk 4 n u) : gr_X (gr_I n) u := (fun i => x (if i.1 = 0 then 3 else 1) i.2, fun i => x (if i.1 = 0 then 0 else 2) i.2)
def gr_uc (S : GK n u) : Fin 5 → gr_T (gr_I n) u := fun r i => S r i.1 i.2
def gr_st (M : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (x : Bk 4 n u) (r : Fin 5) : Bk 4 n u := fun b =>
  if b = 0 then add (x 1) (mix (M r 0) (substitute (S r 0) (x 0))) else if b = 1 then x 2 else if b = 2 then add (x 3) (mix (M r 1) (substitute (S r 1) (x 2))) else x 0
theorem gr_f2 (s : Fin 2) : s = 0 ∨ s = 1 := by revert s; decide
theorem gr_f5 {α : Type} (f : α → Fin 5 → α) (x : α) : Fin.foldl 5 f x = f (f (f (f (f x 0) 1) 2) 3) 4 := by
  rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  rfl
theorem gr_φ_st (L : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (x : Bk 4 n u) (r : Fin 5) :
    gr_φ (gr_st L S x r) = gr_rd gr_sg (gr_G L) (gr_uc S) (gr_φ x) r := by
  refine Prod.ext (funext fun ⟨s, j⟩ => ?_) (funext fun ⟨s, j⟩ => ?_) <;> rcases gr_f2 s with rfl | rfl <;> rfl
theorem gr_φ_gf (L : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (x : Bk 4 n u) : gr_φ (gf L S x) = gr_en gr_sg (gr_G L) (gr_uc S) (gr_φ x) := by
  rw [show gf L S x = _ from gr_f5 (gr_st L S) x, gr_φ_st, gr_φ_st, gr_φ_st, gr_φ_st, gr_φ_st]
  rfl
theorem gr_φ_bij : Function.Bijective (gr_φ (n := n) (u := u)) := by
  refine ⟨fun x y e => funext fun b => funext fun j => ?_, fun p =>
    ⟨fun b j => if b = 0 then p.2 (0, j) else if b = 1 then p.1 (1, j) else if b = 2 then p.2 (1, j) else p.1 (0, j), ?_⟩⟩
  · rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) b with rfl | rfl | rfl | rfl
    · exact congrFun (congrArg Prod.snd e) (0, j)
    · exact congrFun (congrArg Prod.fst e) (1, j)
    · exact congrFun (congrArg Prod.snd e) (1, j)
    · exact congrFun (congrArg Prod.fst e) (0, j)
  · refine Prod.ext (funext fun ⟨s, j⟩ => ?_) (funext fun ⟨s, j⟩ => ?_) <;> rcases gr_f2 s with rfl | rfl <;> rfl
theorem gr_ok (li : LinearLayerStep) {L : Fin 5 → Fin 2 → LinearLayer n u} (hL : ∀ r s, IsInvertible (L r s)) : gr_Ok gr_sg (gr_G L) where
  ss x := funext fun ⟨s, j⟩ => by rcases gr_f2 s with rfl | rfl <;> rfl
  sa _ _ := rfl
  ga r x y := funext fun i => congrFun (li.add (L r i.1) (fun j => x (i.1, j)) fun j => y (i.1, j)) i.2
  gi r x y e := funext fun i => congrFun (hL r i.1 (fun j => x (i.1, j)) (fun j => y (i.1, j)) (funext fun j => congrFun e (i.1, j))) i.2
theorem gr_bI (hn : n ≤ 2 ^ t) : gr_B t 2 (Fintype.card (gr_I n)) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (gr_B.two.mul (.pw hn)).up (by omega)
theorem gr_mx (li : LinearLayerStep) (hu : u ≤ t) (hn : n ≤ 2 ^ t) (M : LinearLayer n u) : gr_C t 5 (mx M) := by
  refine .of (li.circ M) ?_
  have a := (gr_B.pw hn).mul (.lo hu)
  rw [Nat.pow_two]
  exact (gr_B.two.mul (a.mul a)).up (by omega)
theorem gr_G_circ (li : LinearLayerStep) (hu : u ≤ t) (hn : n ≤ 2 ^ t) (L : Fin 5 → Fin 2 → LinearLayer n u) (r : Fin 5) : gr_C t 8 (gr_G L r) :=
  (gr_C.pi (gr_bI hn) fun i => gr_C.pc (IsProj.apply (δ := fun _ : Fin n => V u) i.2)
    ((gr_mx li hu hn (L r i.1)).cp (f := fun (y : gr_Q (gr_I n) u) j => y (i.1, j)) (by fun_prop))).up (by omega)

theorem gr_ends (li : LinearLayerStep) (pk : SelectionStep) (hu : u ≤ t) (hn : n ≤ 2 ^ t) {L : Fin 5 → Fin 2 → LinearLayer n u} (hL : ∀ r s, IsInvertible (L r s)) (b : Fin 2) :
    ∃ E : (Sw (GJ n) u → F2) → gr_T (gr_I n) u, gr_C t 30 E ∧ ∀ S, E (gc L S) = fun i a => gr_uc S (ge b) i a + gr_uc S (ge b) i 0 := by
  obtain ⟨P, cP, hP⟩ := pk (V u) (V u)
  choose L' h1 h2 using fun s => li.inv (hL (ge b) s)
  have bV : gr_B t 1 (Fintype.card (V u)) := by rw [gr_cV]; exact .ex hu
  have bn : gr_B t 1 (Fintype.card (Fin n)) := by rw [Fintype.card_fin]; exact .pw hn
  have b3 : gr_B t 2 3 := ((gr_B.two.mul gr_B.two).le (by omega)).up (by omega)
  have b1 : gr_B t 1 1 := gr_B.two.le (by omega)
  rw [show len (V u) = u by simp] at cP
  have cP' := gr_C.of cP (bV.mul ((b3.mul (.lo hu)).add b3))
  have c1 (s : Fin 2) (l j : Fin n) (e : V u) := cP'.comp ((gr_C.pi (f := fun (c : Sw (GJ n) u → F2) (v : V u) => 1 + c ((s, b, l, j), (0, e), (v, 0))) bV fun v =>
    gr_C.of (IsProj.op (· + ·) (IsProj.const 1) (IsProj.apply (δ := fun _ : Sw (GJ n) u => F2) _)) b1).pair (.pj (IsProj.const fun v : V u => v)))
  have c2 (i : gr_I n) (e : V u) := gr_C.pc (IsProj.apply (δ := fun _ : Fin n => V u) i.2) ((gr_mx li hu hn (L' i.1)).comp
    (gr_C.pi (f := fun (c : Sw (GJ n) u → F2) (l : Fin n) => P (fun v => 1 + c ((i.1, b, l, i.2), (0, e), (v, 0)), fun v => v)) bn fun l => c1 i.1 l i.2 e))
  refine ⟨fun c i e => mx (L' i.1) (fun l => P (fun v => 1 + c ((i.1, b, l, i.2), (0, e), (v, 0)), fun v => v)) i.2,
    (gr_C.pi (gr_bI hn) fun i => gr_C.pi bV fun e => c2 i e).up (by omega), fun S => funext fun ⟨s, j⟩ => funext fun e => ?_⟩
  show mx (L' s) (fun l => P (fun v => 1 + gc L S ((s, b, l, j), (0, e), (v, 0)), fun v => v)) j = S (ge b) s j e + S (ge b) s j 0
  have key : (fun l => P (fun v => 1 + gc L S ((s, b, l, j), (0, e), (v, 0)), fun v => v)) =
      mx (L (ge b) s) fun j' => if j' = j then S (ge b) s j e + S (ge b) s j 0 else 0 := funext fun l => by
    have z (j' : Fin n) : blk (L (ge b) s) l j' 0 = 0 := by
      have := li.blk_add (L (ge b) s) l j' 0 0
      rwa [add_zero, gr_vv] at this
    rw [li.sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun j' _ ne => by rw [ite_eq_right ne, z], ite_eq_left rfl, li.blk_add]
    have g (v : V u) : gc L S ((s, b, l, j), (0, e), (v, 0)) =
        if 0 + blk (L (ge b) s) l j (S (ge b) s j e) = v + blk (L (ge b) s) l j (S (ge b) s j 0) then 0 else 1 := rfl
    generalize blk (L (ge b) s) l j (S (ge b) s j e) = x at g ⊢
    generalize blk (L (ge b) s) l j (S (ge b) s j 0) = y at g ⊢
    obtain ⟨v, hv, ev⟩ := hP (fun v => 1 + gc L S ((s, b, l, j), (0, e), (v, 0))) (fun v => v) ⟨x + y, by
      show 1 + gc L S ((s, b, l, j), (0, e), (x + y, 0)) = 1
      rw [g, ite_eq_left (by rw [zero_add, add_assoc, gr_vv, add_zero]), add_zero]⟩
    have hv' : 1 + gc L S ((s, b, l, j), (0, e), (v, 0)) = 1 := hv
    rw [g] at hv'
    have q : 0 + x = v + y := Classical.byContradiction fun ne => by
      rw [ite_eq_right ne] at hv'
      exact absurd hv' (by decide)
    rw [zero_add] at q
    rw [ev, q, add_assoc, gr_vv, add_zero]
  rw [key, h1]
  exact ite_eq_left rfl
end

theorem fourBranchKeyStep (li : LinearLayerStep) (hi : HittingStep) (pk : SelectionStep) (so : LinearSystemStep) : FourBranchKeyStep := by
  obtain ⟨c, co⟩ := gr_core hi so
  refine ⟨c + 70, fun n u t L hu hn hL => ?_⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, gr_B t 12 m ∧ ∀ x, gr_B t 12 x → x ≤ m := ⟨_, gr_B.rf, fun _ h => h⟩
  rw [← Nat.mul_succ]
  have ps : IsProj (gr_sg (n := n) (u := u)) := by unfold gr_sg; fun_prop
  have pφ : IsProj (gr_φ (n := n) (u := u)) := by unfold gr_φ; fun_prop
  obtain ⟨A, cA, hA⟩ := co (gr_I n) u t m gr_sg (gr_G L) (gr_bI hn) hu hm hm' ps (gr_G_circ li hu hn L) (gr_ok li hL)
  obtain ⟨E0, c0, h0⟩ := gr_ends li pk hu hn hL 0
  obtain ⟨E4, c4, h4⟩ := gr_ends li pk hu hn hL 1
  have f : IsProj fun z : (Sw (GJ n) u → F2) × (Fin m → Bk 4 n u × Bk 4 n u) => z.1 := IsProj.id.fst
  have p1 : IsProj fun (z : (Sw (GJ n) u → F2) × (Fin m → Bk 4 n u × Bk 4 n u)) (i : Fin m) => (gr_φ (z.2 i).1, gr_φ (z.2 i).2) :=
    IsProj.pi fun i => IsProj.prodMk (pφ.comp (by fun_prop)) (pφ.comp (by fun_prop))
  have p2 : IsProj fun (T : Fin 5 → gr_T (gr_I n) u) (r : Fin 5) (s : Fin 2) (i : Fin n) => T r (s, i) := by fun_prop
  have cc : gr_C t (c + 70) _ := (gr_C.pc p2 (cA.comp (((c0.cp f).pair (c4.cp f)).pair (.pj p1)))).up (by omega)
  have bm : gr_B t (c + 70) m := hm.up (by omega)
  refine ⟨m, bm, _, cc, fun S hS => ?_⟩
  have w := hA (gr_uc S) fun r i => hS r i.1 i.2
  rw [← law_pi_unif (K := fun _ : Fin m => Bk 4 n u) fun _ => law_bijective gr_φ_bij, pr_law] at w
  refine w.trans (Law.pr_mono _ fun x g => ?_)
  obtain ⟨g1, g2⟩ := g (fun i => gr_uc S 0 i 0) (fun i => gr_uc S 4 i 0) ((E0 (gc L S), E4 (gc L S)), fun i => (gr_φ (x i), gr_φ (gf L S (x i))))
    (Prod.ext (Prod.ext (h0 S) (h4 S)) (funext fun i => Prod.ext rfl (gr_φ_gf L S (x i))))
  refine ⟨fun r s i => g1 r (s, i), funext fun y => gr_φ_bij.1 ?_⟩
  rw [gr_φ_gf, gr_φ_gf]
  exact g2 _

end BlockCiphers.SecretSBoxes
