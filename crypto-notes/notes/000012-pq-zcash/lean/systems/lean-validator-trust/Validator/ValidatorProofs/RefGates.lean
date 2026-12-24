import Validator.ValidatorProofs.Alg
import Validator.ValidatorParts.Ref
import Seal.Steps
/-! The gates in closed form; degrees; a file that differs from the reference passes at few coins. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
namespace ByteValidator
theorem lsum_eq {α} (l : List α) (f : α → F) : lsum l f = (l.map f).sum := by
  rw [lsum, List.sum_eq_foldl, List.foldl_map]
theorem get_vec (a : V) (n : ℕ) : a[n % 1600]! = vec a (nIx n) :=
  congrArg (fun i : ℕ => a[i]!) (by simp only [eno, lno, nIx, Fin.val_ofNat]; omega)
theorem vec_addRc (u : V) (j a) : vec (addRcV u j a) = addRc (u[·]!) j (vec a) := funext fun n => by
  rw [addRcV, vec_tab, addRc]
  refine congrArg (vec a n + ·) (if_ctx_congr ?_ (fun h => ?_) fun _ => rfl) <;> simp only [eno, lno, Fin.ext_iff, Fin.val_zero] at *
  · omega
  · rw [h.1, h.2]; simp
theorem gatesV_eq (x u w : V) : gatesV x u w = ∑ i ∈ range 112, w[i]! * Sym kp (ZE[·]!) (x[·]!) (u[·]!) (i / 4) (i % 4) := by
  have a : vec (addRcV u 2 (chiV (LV (addRcV u 1 (chiV (LV (addRcV u 0 x))))))) = fwd kp (x[·]!) (u[·]!) := by
    simp only [vec_addRc, vec_chiV, vec_LV, fwd, rnd, lin_L]; rfl
  have c : vec (tab 1600 fun i => x[i]! + (x[nb i 1]! + 1) * (chiV x)[nb i 2]!) = Seal.chiInv fun n => x[ixN n]! := funext fun n => by
    rw [vec_tab, show nb _ 1 = _ from nb_eno n 1, show nb _ 2 = _ from nb_eno n 2]
    have := congrFun (vec_chiV x) (n.1 + 2, n.2)
    rw [vec] at this; rw [this]; rfl
  simp only [gatesV, sum_eq, Sym, symz, pl, pk, pkV]
  generalize addRcV u 2 _ = A at a
  generalize tab 1600 _ = C at c
  have v : ∀ n q, viewV x A (LV A) C (LiV C) n q = view kp (x[·]!) (u[·]!) n q := fun n q => by
    match q with
    | 0 | 7 | _ + 8 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 => simp only [viewV, view, get_vec, vec_LV, vec_LiV, a, c, bwd, Seal.Kp.Bk, lin_L, lin_Li]
  simp only [v]
theorem le_mx (f : ℕ → ℕ) : ∀ {n i}, i < n → f i ≤ mx n f
  | n + 1, i, h => by
    rw [mx, Nat.fold_succ]
    exact (Nat.lt_succ_iff_lt_or_eq.1 h).elim (fun l => le_max_of_le_left (le_mx f l)) fun e => e ▸ le_max_right _ _
theorem le_lmx {α} (f : α → ℕ) {l : List α} {a} (h : a ∈ l) : f a ≤ lmx l f := by
  have : ∀ (l : List α) s, s ≤ l.foldl (fun s a => max s (f a)) s ∧ ∀ a ∈ l, f a ≤ l.foldl (fun s a => max s (f a)) s := fun l => by
    induction l with
    | nil => exact fun _ => ⟨le_rfl, nofun⟩
    | cons b l i => exact fun s => ⟨(le_max_left _ _).trans (i _).1, List.forall_mem_cons.2 ⟨(le_max_right _ _).trans (i _).1, (i _).2⟩⟩
  exact (this l 0).2 a h
theorem get_push {α} [Inhabited α] (a : Array α) (v : α) (i : ℕ) : (a.push v)[i]! = if i = a.size then v else a[i]! := by
  simp only [getElem!_def, Array.getElem?_push]; split_ifs <;> rfl
abbrev Om := (ℕ → ℕ → F) × (ℕ → F)
theorem sym_at (e x u : ℕ → Om → F) (y v) : Sym kp e x u y v = fun ω => Sym kp (e · ω) (x · ω) (u · ω) y v :=
  funext fun ω => map_Sym kp e x u (Pi.evalRingHom (fun _ : Om => F) ω) y v
section
open MvPolynomial
variable {σ : Type} (pk : Om → σ → F)
def LowDeg (d : ℕ) (f : Om → F) : Prop := 256 ≤ d ∨ ∃ p : MvPolynomial σ F, p.totalDegree ≤ d ∧ ∀ ω, f ω = eval (pk ω) p
variable {pk}
theorem LowDeg.cst (c : F) : LowDeg pk 0 fun _ => c := .inr ⟨C c, (totalDegree_C _).le, fun _ => (eval_C _).symm⟩
theorem lowFil : Fil (LowDeg pk) where
  mono h l := h.imp (·.trans l) (.imp fun _ => .imp_left (·.trans l))
  add := by
    rintro a r s (h | ⟨p, x, y⟩) (k | ⟨q, z, t⟩)
    exacts [.inl h, .inl h, .inl k, .inr ⟨p + q, (totalDegree_add _ _).trans (max_le x z), fun ω => by rw [map_add, ← y, ← t]; rfl⟩]
  mul := by
    rintro a b r s (h | ⟨p, x, y⟩) (k | ⟨q, z, t⟩)
    exacts [.inl (by omega), .inl (by omega), .inl (by omega),
      .inr ⟨p * q, (totalDegree_mul _ _).trans (add_le_add x z), fun ω => by rw [map_mul, ← y, ← t]; rfl⟩]
  nat k := LowDeg.cst k
theorem LowDeg.var {f : Om → F} (i : σ) (h : ∀ ω, f ω = pk ω i) : LowDeg pk 1 f := .inr ⟨X i, (totalDegree_X _).le, fun ω => (h ω).trans (eval_X _).symm⟩
variable {d : ℕ}
theorem LowDeg.sum {n} {f : Om → ℕ → F} (h : ∀ i < n, LowDeg pk d (f · i)) : LowDeg pk d fun ω => ByteValidator.sum n (f ω) := by
  have := lowFil.sum (range n) fun i m => h i (mem_range.1 m)
  rwa [show ∑ i ∈ range n, (f · i) = fun ω => ByteValidator.sum n (f ω) from funext fun ω => by rw [sum_eq, Finset.sum_apply]] at this
theorem LowDeg.lsum {α} {f : Om → α → F} (l : List α) (h : ∀ i ∈ l, LowDeg pk d (f · i)) : LowDeg pk d fun ω => ByteValidator.lsum l (f ω) := by
  simp only [lsum_eq]
  induction l with
  | nil => exact lowFil.zero
  | cons a l i => exact lowFil.add (h a (.head _)) (i fun b m => h b (.tail _ m))
theorem LowDeg.view {x : Om → ℕ → ℕ → F} (im) {lo hi} (h : ∀ l ∈ lo ++ hi, ∀ z < 64, LowDeg pk 1 (x · l z)) : LowDeg pk 1 fun ω => viewP im (x ω) lo hi :=
  lowFil.add (.sum fun z t => lowFil.cmul (.cst _) (.lsum _ fun l m => h l (List.mem_append_left _ m) z t))
    (.sum fun z t => lowFil.cmul (.cst _) (.lsum _ fun l m => h l (List.mem_append_right _ m) z t))
theorem LowDeg.tab {n} {f : Om → ℕ → F} (h : ∀ i < n, LowDeg pk d (f · i)) (i : ℕ) : LowDeg pk d fun ω => (tab n (f ω))[i]! := by
  simp only [tab_get']; split; exacts [h _ ‹_›, lowFil.zero]
variable {x : Om → ℕ → ℕ → F} {w : Om → ℕ → F} (hx : ∀ l < 2 ^ 19, ∀ z < 64, LowDeg pk 1 (x · l z)) (hw : ∀ k < 2 ^ 25, LowDeg pk 1 (w · k))
include hx hw
theorem Ex.low (e : Ex) : LowDeg pk e.deg fun ω => e.ev (x ω) (w ω) := by
  induction e with
  | view im lo hi =>
    unfold Ex.deg; split
    · exact .view im fun l m => hx l (of_decide_eq_true (List.all_eq_true.1 ‹_› l m))
    · exact .inl le_rfl
  | pub k => unfold Ex.deg; split; exacts [hw k ‹_›, .inl le_rfl]
  | cst c => exact .cst c
  | add a b i j => exact lowFil.add (lowFil.mono i (le_max_left _ _)) (lowFil.mono j (le_max_right _ _))
  | mul a b i j => exact lowFil.mul i j
  | sum n f i => exact .sum fun j l => lowFil.mono (i j) (le_mx (fun i => (f i).deg) l)
  | gates v c u i j k =>
    unfold Ex.deg; split
    · rename_i h
      have t := fun {n} {v : ℕ → Ex} (i : ∀ a, LowDeg pk (v a).deg fun ω => (v a).ev (x ω) (w ω)) (h : mx n (fun i => (v i).deg) ≤ 1) =>
        LowDeg.tab (f := fun ω i => (v i).ev (x ω) (w ω)) fun a l => lowFil.mono (i a) ((le_mx (fun i => (v i).deg) l).trans h)
      simp only [Ex.ev, gatesV_eq, ← sum_eq]
      refine .sum fun a _ => lowFil.mul (a := 1) (b := 4) (t k h.2.2 a) ?_
      have := lowFil.Sym kp (fun n => .cst ZE[n]!) (t i h.1) (t j h.2.1) (a / 4) (a % 4)
      rwa [sym_at] at this
    · exact .inl le_rfl
theorem PFile.low (P : PFile) (fw i : ℕ) : LowDeg pk (P.degs fw)[i]! fun ω => (P.vals fw (x ω) (w ω))[i]! := by
  have : ∀ (l : List Wire) (a : Om → V) (d : Array ℕ), (∀ ω, (a ω).size = d.size) → (∀ i : ℕ, LowDeg pk d[i]! fun ω => (a ω)[i]!) →
      LowDeg pk (l.foldl (fun d q => d.push (dg fw d q)) d)[i]! fun ω => (l.foldl (fun a q => a.push (P.ev fw (x ω) (w ω) a q)) (a ω))[i]! := fun l => by
    induction l with
    | nil => exact fun _ _ _ h => h i
    | cons q l ih =>
      refine fun a d s h => ih _ _ (by simp [s]) fun i => ?_
      simp only [get_push, s, PFile.ev, dg]
      split_ifs with e t k
      · refine .view (x := fun ω => lbit (x ω)) _ fun l m z t => ?_
        rw [List.take_append_drop] at m
        unfold lbit; split
        · exact lowFil.zero
        · exact hx l (by simpa [*] using List.all_eq_true.1 k l m) z t
      · exact .inl le_rfl
      · refine lowFil.add (lowFil.mono (lowFil.add (lowFil.mono (lowFil.add (lowFil.mono (.cst _) (Nat.zero_le _))
          (.lsum _ fun u m => lowFil.mono (h u) (le_lmx (d[·]!) m))) (le_max_left _ _))
          (lowFil.mono (.lsum _ fun u m => lowFil.cmul (.cst _) (lowFil.mono (h u.1) (le_lmx (fun u : ℕ × F => d[u.1]!) m))) (le_max_right _ _))) (le_max_left _ _))
          (lowFil.mono (.lsum _ fun u m => lowFil.mono (lowFil.mul (h u.1) (h u.2)) (le_lmx (fun u : ℕ × ℕ => d[u.1]! + d[u.2]!) m)) (le_max_right _ _))
      · exact hw _ ‹_›
      · exact .inl le_rfl
      · exact h i
  simpa only [Array.foldl_toList, degs, vals] using this P.W.toList (fun _ => #[]) #[] (fun _ => rfl) fun _ => lowFil.zero
omit hx hw
theorem LowDeg.few [Fintype σ] {f g : Om → F} (a : LowDeg pk 8 f) (b : LowDeg pk 8 g) {ω} (n : f ω ≠ g ω) {u : (σ → F) → Om} (e : ∀ r, pk (u r) = r)
    {i : Fintype (σ → F)} : PolyMultLevels.Pr (fun r => f (u r) = g (u r)) ≤ 1 / 2 ^ 125 := by
  obtain h | ⟨p, x, y⟩ := lowFil.add a b
  · omega
  have z : ∀ ω, f ω = g ω ↔ eval (pk ω) p = 0 := fun ω => by rw [← y, Pi.add_apply, CharTwo.add_eq_zero]
  simp only [z, e]
  refine (Seal.zippel (fun h => n ((z ω).2 (by rw [h, map_zero]))) x).trans_eq ?_
  rw [F.card]; norm_num
end
def pack (ω : Om) : Coin := fun i => if i.1 < 2 ^ 25 then ω.1 (i / 64) (i % 64) else ω.2 (i - 2 ^ 25)
theorem test_few (P : PFile) (fw fa T) (h : P.fixedOk fw fa T = true) {x w} (n : ¬ P.agree fw T x (cut3 w) = true) {i : Fintype Coin} :
    PolyMultLevels.Pr (fun r : Coin => P.agree fw T (xR r) (cut3 (wR r)) = true) ≤ 1 / 2 ^ 125 := by
  have hx : ∀ l < 2 ^ 19, ∀ z < 64, LowDeg pack 1 (·.1 l z) := fun l a z b => .var ⟨64 * l + z, by omega⟩ fun ω => by
    rw [pack, if_pos (show 64 * l + z < _ by omega)]; exact congrArg₂ ω.1 (show l = (64 * l + z) / 64 by omega) (show z = (64 * l + z) % 64 by omega)
  have hw : ∀ k < 2 ^ 25, LowDeg pack 1 (cut3 ·.2 k) := fun k a => by
    unfold cut3; split
    · exact lowFil.zero
    · exact .var ⟨2 ^ 25 + k, by omega⟩ fun ω => by rw [pack, if_neg (show ¬ 2 ^ 25 + k < _ by omega)]; exact congrArg ω.2 (Nat.add_sub_cancel_left _ _).symm
  have e : ∀ r, pack (xR r, wR r) = r := fun r => funext fun i => by
    have := i.2
    unfold pack xR wR; split <;> refine congrArg r (Fin.ext ?_) <;> simp only [Fin.val_ofNat] <;> omega
  simp only [PFile.fixedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, d⟩, m⟩, h⟩ := h
  have v := fun i : ℕ => lowFil.mono (P.low hx hw fw i) (show _ ≤ 8 by
    rw [getElem!_def]; cases k : (P.degs fw)[i]?
    exacts [Nat.zero_le _, by simpa using Array.all_eq_true'.1 d _ (Array.mem_of_getElem? k)])
  simp only [PFile.agree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, not_and_or, not_forall] at n ⊢
  obtain ⟨⟨_ | z, j⟩, k, n⟩ | n := n
  · exact (n rfl).elim
  · refine (PolyMultLevels.Pr_mono fun r s => ?_).trans (LowDeg.few (v P.az[j]!) (lowFil.mono (z.low hx hw) (by simpa using (h _ k).2)) (ω := (x, w)) (by simpa using n) e)
    simpa using s.1 _ k
  · exact (PolyMultLevels.Pr_mono fun r s => s.2).trans (LowDeg.few (.lsum _ fun i _ => v P.az[i]!) (lowFil.mono (Ex.low hx hw _) m) (ω := (x, w)) n e)
end ByteValidator
