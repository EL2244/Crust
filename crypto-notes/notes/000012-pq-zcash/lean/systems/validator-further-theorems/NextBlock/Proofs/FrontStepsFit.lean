import NextBlock.Code.CloserFrontWords
import NextBlock.Proofs.ProverFits
import Acceptance.AcceptanceProofs.FrontLevels
/-! The closer's words fit the first three steps, with the words given. -/
open Finset Module
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels Prog _root_.Seal
theorem ml_congr {r : List F} {f g} (h : ∀ i < 2 ^ r.length, f i = g i) : ml r f = ml r g := by
  rw [ml_apply, ml_apply]; exact sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem getD0 (a : V) (i) : a.getD i 0 = a[i]! := Array.getElem!_eq_getD.symm
theorem eqP_nil (m r A B) : (if r = [] then .pure () else eqP m r A B) = eqP m r A B := by split; exacts [by subst r; rfl, rfl]
theorem ft_eqs (C m) : ∀ (r : List F) (A B : Array V) v, v = ml r (fun i => ∑ k ∈ range m, (A[i]!)[k]! * (B[i]!)[k]!) + C →
    Ft (fun s _ => s.1.length = r.length ∧ s.2 = ∑ k ∈ range m, ml s.1 (fun i => (A[i]!)[k]!) * ml s.1 (fun i => (B[i]!)[k]!) + C) (eqs r v) (eqP m r A B) (18 * r.length)
  | [], _, _, _, e => .pure ⟨rfl, by simpa only [ml_nil] using e⟩
  | x :: r, A, B, v, e => by
    refine Ft.le (n := 2 + (16 + 18 * r.length)) (.send rfl (.round (by decide) fun co _ _ => ?_)) (by simp; omega)
    have g : ∀ (A : Array V), ∀ i < 2 ^ r.length, ∀ k ∈ range m, ((rowsAt m (2 ^ r.length) co[0]! A)[i]!)[k]! = (A[2 * i]!)[k]! + co[0]! * ((A[2 * i]!)[k]! + (A[2 * i + 1]!)[k]!) :=
      fun A i l k n => by rw [rowsAt, tab_get _ l, tab_get _ (mem_range.1 n)]
    refine (ft_eqs C m r _ _ _ ?_).fin fun s _ y => ⟨congrArg (· + 1) y.1, y.2.trans (congrArg (· + C) (sum_congr rfl fun k n => ?_))⟩
    · simp only [e, ml_cons, ml_apply r, id, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, sum_eq, add_right_comm _ C, mul_sum, mul_add, ← sum_add_distrib]
      refine congrArg (· + C) (sum_congr rfl fun i l => sum_congr rfl fun k n => ?_)
      rw [g A i (mem_range.1 l) k n, g B i (mem_range.1 l) k n, eqL_get (mem_range.1 l)]
      linear_combination (eqN (r[·]!) r.length i * (x * ((A[2 * i + 1]!)[k]! * (B[2 * i + 1]!)[k]! + (A[2 * i]!)[k]! * (B[2 * i + 1]!)[k]! + (A[2 * i + 1]!)[k]! * (B[2 * i]!)[k]!) -
        co[0]! * ((A[2 * i]!)[k]! * (B[2 * i]!)[k]!))) * two0
    · have t : ∀ A : Array V, ml s.1 (fun i => ((rowsAt m (2 ^ r.length) co[0]! A)[i]!)[k]!) = ml (co[0]! :: s.1) (fun i => (A[i]!)[k]!) := fun A => by
        rw [ml_cons]; exact ml_congr fun i l => by rw [g A i (y.1 ▸ l) k n]; linear_combination (co[0]! * (A[2 * i]!)[k]!) * two0
      exact congrArg₂ _ (t A) (t B)
theorem ft_cross (Λ : F) : ∀ k n p v (A B : ℕ → F) (a b : V), a.size = n → (∀ j < n, a[j]! = A j ∧ b[j]! = B j) → p ≠ 0 → halve k n ≤ 4 → v = ∑ j ∈ range n, A j * B j + p * Λ →
    Ft (fun w _ => w.2.2 = ∑ j ∈ range n, w.1[j]! * A j + ∑ j ∈ range n, w.2.1[j]! * B j + Λ) (cross k n p v) (crossP k n a b) (18 * k + 20)
  | 0, n, p, v, A, B, a, b, sa, t, h, l, e => by
    refine (Ft.send sa (.round (n := 0) ⟨by decide, l.trans_lt (by decide), n.zero_le⟩ fun g s _ => .pure ?_)).le (by rw [halve] at l; omega)
    dsimp only
    rw [sum_congr rfl fun j m => by rw [get_map _ (s ▸ mem_range.1 m), mul_right_comm], sum_congr (f := fun j => (Array.map _ _)[j]! * B j) rfl fun j m => by
      rw [get_map _ (sa ▸ mem_range.1 m), (t j (mem_range.1 m)).1, mul_right_comm], e, dot_eq,
      sum_congr (f := fun j => g[j]! * _) rfl fun j m => by rw [(t j (mem_range.1 m)).1], ← sum_mul, ← sum_mul]
    field_simp; ring
  | k + 1, n, p, v, A, B, a, b, sa, t, h, l, e => by
    let u : (ℕ → F) → ℕ → F := fun A i => if (n + 1) / 2 + i < n then A ((n + 1) / 2 + i) else 0
    have hv : ∀ x y A i, _root_.Seal.halve n x y A i = x * A i + y * u A i := fun x y A i => by
      simp only [_root_.Seal.halve, u, LinearMap.pi_apply]; split_ifs <;> simp
    have hi : ∀ j, hiAt n a j = u A j ∧ hiAt n b j = u B j := fun j => by simp only [hiAt, u]; split; exacts [t _ ‹_›, ⟨rfl, rfl⟩]
    have sp : ∑ j ∈ range n, A j * B j = ∑ j ∈ range ((n + 1) / 2), A j * B j + ∑ j ∈ range ((n + 1) / 2), u A j * u B j := by
      rw [← sum_range_add_sum_Ico _ (show (n + 1) / 2 ≤ n by omega), sum_Ico_eq_sum_range]
      exact congrArg _ ((sum_congr rfl fun j m => by simp only [u]; rw [mem_range] at m; rw [if_pos (by omega), if_pos (by omega)]).trans
        (sum_subset (range_mono (by omega)) fun j _ m => by simp only [u]; rw [mem_range] at m; rw [if_neg (by omega), zero_mul]))
    refine (Ft.send (m := 2) rfl (.round (n := 18 * k + 20) (by decide) fun x _ _ => ?_)).le (by omega)
    dsimp only
    generalize e' : (if x[0]! = 0 then (1 : F) else x[0]!) = y
    have y0 : y ≠ 0 := by rw [← e']; split; exacts [one_ne_zero, ‹_›]
    refine (ft_cross Λ k _ _ _ (_root_.Seal.halve n 1 y A) (_root_.Seal.halve n y 1 B) _ _ (tab_size ..) (fun j m => ?_) (mul_ne_zero h y0) l ?_).fin fun w _ z => z.trans ?_
    · simp only [tab_get _ m, hv, hi, one_mul, t j (by omega), and_self]
    · simp only [hv, hi, e, sp, sum_eq, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, mul_add, mul_sum, ← add_assoc, add_right_comm _ (y * (p * Λ)), ← sum_add_distrib]
      exact congrArg₂ _ (sum_congr rfl fun j m => by simp only [t j (by have := mem_range.1 m; omega)]; ring) (by ring)
    · exact congrArg (· + Λ) (congrArg₂ _ (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one])
        (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one]))
variable {ι : Type} {wd : ι → V → Array V} {Y : ℕ → ℕ → ℕ → F} {L : ℕ}
theorem XV_get {u : Un ι} {i} (o : ∀ w, u.G.size ≤ w → u.Xt wd Y i w = 0) (w : ℕ) : (u.XV wd Y i)[w]! = u.Xt wd Y i w := by
  unfold Un.XV Un.Xt at *
  cases e : u.its[i]? <;> rw [e] at o
  · rfl
  · simp only [Option.elim_some, Prog.XV, tab_get'] at o ⊢
    split; exacts [rfl, (o w (by omega)).symm]
theorem ab_seg {x : Dy ι} (h : x.Inv wd Y L) (q) : let z := x.ab wd Y; segV z.1 z.2.1 q = seg (fun x j => x.u.Xr wd Y x.r x.T[j]!.1) q x ∧
    segV z.1 z.2.2 q = seg (fun x j => Bv x.T[j]!.2 (x.u.Xr wd Y x.r)) q x := by
  have f : ∀ n (w : ℕ), (Nat.fold n (fun i _ (s : V) => tab x.u.G.size fun w => s[w]! + (eqL x.r)[i]! * x.u.Xt wd Y i w) #[])[w]! = ∑ i ∈ range n, (eqL x.r)[i]! * x.u.Xt wd Y i w := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i => intro w; rw [Nat.fold_succ, tab_get', i]; split; exacts [(sum_range_succ ..).symm, (sum_eq_zero fun j _ => by rw [(h.sat j).out w (by omega), mul_zero]).symm]
  have g : ∀ w, _ = x.u.Xr wd Y x.r w := fun w => (f x.u.its.size w).trans (x.u.live h.len (f := (· w)) rfl fun i l => by rw [Un.Xt, Array.getElem?_eq_getElem l]; rfl).symm
  simp only [Dy.ab, segV, seg, tab_size, bv, getD0, fun i => XV_get (h.sat i).out, g, lsum_eq]
  split; exacts [by rw [tab_get _ (by omega), tab_get _ (by omega)]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
theorem wts_mv (β : ℕ → ℕ → ℕ → F) {x : Dy ι} (h : x.Inv wd Y L) (U) : Mv (2 ^ L * 3200)
    (fun n => if n < 2 ^ L * 3200 then β (n % 2 ^ L) (n / 2 ^ L / 64) (n / 2 ^ L % 64) else 0) U (x.wts (2 ^ L) U) (x.Φ β) := by
  generalize eX : (fun n => _) = X
  have out : ∀ n, 2 ^ L * 3200 ≤ n → X n = 0 := fun n l => eX ▸ if_neg l.not_gt
  have sp : ∀ c k (im : V) o (ls : List ℕ) U, (∀ l ∈ ls, l = NOL ∨ c + l / 50 < 2 ^ L) → Mv (2 ^ L * 3200) X U (spread (2 ^ L) c k im o ls U)
      (k * ∑ z ∈ range 64, im[o + z]! * (ls.map (lbit (xs β c) · z)).sum) := fun c k im o ls U hl => by
    refine (Mv.fold (d := fun l => k * ∑ z ∈ range 64, im[o + z]! * lbit (xs β c) l z) (fun U l t => ?_) U).congr ?_
    · unfold lbit; split
      · exact Mv.refl.congr (by simp)
      · have a := (hl l t).resolve_left ‹_›
        refine (Mv.fold (fun U z _ => Mv.acc out U (2 ^ L * (64 * (l % 50) + z) + (c + l / 50)) (k * im[o + z]!)) U).congr ?_
        rw [sum_range_list, mul_sum]
        refine sum_congr rfl fun z m => ?_
        rw [mem_range] at m
        rw [← eX]; dsimp only
        rw [if_pos (by have := Nat.mul_le_mul_left (2 ^ L) (show 64 * (l % 50) + z + 1 ≤ 3200 by omega); rw [Nat.mul_succ] at this; omega), mod_of a, div_of a, mod_of m, div_of m, mul_assoc]; rfl
    · clear hl; induction ls <;> simp [mul_add, sum_add_distrib, *]
  refine Mv.fold (fun U i m => (Mv.fold (d := fun w => (eqL x.r)[i]! * (x.o[w]! * (x.u.G.vw w).elim 0 (x.u.G.view (xs β (x.u.c + i * x.u.s))))) (fun U w _ => ?_) U).congr (mul_sum ..)) U
  cases v : x.u.G.vw w
  · exact Mv.refl.congr (by simp)
  · have k := fun l y => (h.wf.ln _ _ v l y).imp_right fun b => show x.u.c + i * x.u.s + l / 50 < 2 ^ L by have := h.site i (List.mem_range.1 m); omega
    refine ((sp _ _ _ 0 _ U fun l m => k l (List.mem_append_left _ m)).trans (sp _ _ _ 64 _ _ fun l m => k l (List.mem_append_right _ m))).congr ?_
    simp only [Option.elim_some, Prog.view, viewOf, sum_eq, lsum_eq, zero_add, ← mul_add, mul_assoc]
theorem ft_down1 (d) {x : Dy ι} {v C} (h : x.Inv wd Y L) (f : x.Fin (d + 1)) (n : v = x.claim wd Y + C) :
    Ft (fun s _ => ((s.1.Inv wd Y L ∧ s.1.Mid d) ∧ s.1.u = x.u) ∧ s.2 = s.1.pend wd Y + C) (down1 d x v) (down1P wd Y d x) 576 := by
  obtain ⟨u, o, r, _, _⟩ := x
  obtain ⟨wf, st, si, sz, ln⟩ := h
  obtain ⟨rl, s, sp, fi⟩ := f
  dsimp only [down1, down1P] at *
  have tk := Sup.take (G := u.G) (al := u.al) (· ∈ u.G.tg u.md.ents[d]!) u.md.ents[d]! (t := #[])
    ((Sup.fold (l := u.md.sums[d]!) (fun _ _ z _ h => h.expand (G := u.G) (al := u.al) z) sp).off u.G.n) (fun _ m => by simp at m) fun _ => id
  generalize e1 : List.foldl (u.G.expand u.al) o _ = o1 at tk ⊢
  generalize e2 : u.G.take _ _ _ _ = t at tk ⊢
  have md : ∀ r : List F, r.length ≤ 32 → Dy.Mid d ⟨u, t.1, r, t.2, 0⟩ := fun r l => ⟨l, by simpa using tk.2.2, _, (ons _ _).2 tk.1,
    fun e m => ⟨(ons (o := #[]) _ _).1 _ (.inr (tk.2.1 e m).1), fun z y => (ons (o := #[]) _ _).1 _ (.inr ((tk.2.1 e m).2 z y))⟩, fi⟩
  have mv := fun i => ((Mv.fold (l := u.md.sums[d]!) (fun o z _ => (st i).expand wf o z) o).trans
    ((Mv.acc (st i).out _ u.G.n o1[u.G.n]!).trans ((st i).take u.md.ents[d]! _ #[]))) sz
  simp only [e1, e2] at mv
  have n' : v + o1[u.G.n]! * ByteValidator.sum u.its.size ((eqL r)[·]!) = ml r fun i => En t.1 (u.Xt wd Y i) + Tv t.2 (u.Xt wd Y i) + C := by
    refine by_contra fun y => ne_add (a := o1[u.G.n]! * ByteValidator.sum u.its.size ((eqL r)[·]!)) (t := v) (v := ml r _) (fun z => y (by rw [z, add_comm])) (Eq.trans ?_ n.symm)
    have := u.live (wd := wd) (Y := Y) ln (f := (· u.G.n)) rfl (g := fun _ => 1) fun _ _ => X_n _ _
    simp only [mul_one] at this
    rw [add_comm, sum_eq, ← this, ml_add, ml_const, ← add_assoc, ← ml_mul, ← ml_add]
    refine (congrArg (· + C) ((ml_En _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))).symm
    rw [(mv i).2, show Tv #[] _ = 0 from rfl]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
    rw [add_assoc, add_assoc, aa, add_zero, add_left_comm, aa, add_zero]
  by_cases z : t.2.size = 0
  · rw [if_pos z, if_pos z, ite_self]
    refine .pure ⟨⟨⟨⟨wf, st, si, (mv 0).1, ln⟩, md r rl⟩, rfl⟩, n'.trans ?_⟩
    simp only [Dy.pend, Tv, z, sum_range_zero, add_zero, ml_add, ml_const, ml_En]; rfl
  rw [if_neg z, if_neg z, eqP_nil]
  generalize eR : tab (2 ^ r.length) _ = R
  have g : ∀ i < 2 ^ r.length, ∀ k < t.2.size + 1, ((R.map (·.1))[i]!)[k]! = (if k < t.2.size then u.Xt wd Y i t.2[k]!.1 else En t.1 (u.Xt wd Y i)) ∧
      ((R.map (·.2))[i]!)[k]! = if k < t.2.size then Bv t.2[k]!.2 (u.Xt wd Y i) else 1 := fun i l k m => by
    have s : i < R.size := by rwa [← eR, tab_size]
    rw [getElem!_pos (R.map _) i (by simpa using s), getElem!_pos (R.map _) i (by simpa using s), Array.getElem_map, Array.getElem_map, ← getElem!_pos R i s, ← eR, tab_get _ l]
    simp only [tab_get _ m, bv, getD0, XV_get (st i).out, sum_eq, lsum_eq]; exact ⟨rfl, rfl⟩
  refine ((ft_eqs C _ r _ _ _ (n'.trans ?_)).fin fun s _ y => ⟨⟨⟨⟨wf, st, si, (mv 0).1, y.1 ▸ ln⟩, md _ (y.1 ▸ rl)⟩, rfl⟩, y.2.trans (congrArg (· + C) ?_)⟩).le (by omega)
  · rw [ml_add, ml_const]
    refine congrArg (· + C) (ml_congr fun i l => ?_)
    rw [sum_congr rfl fun k m => by rw [(g i l k (mem_range.1 m)).1, (g i l k (mem_range.1 m)).2], sum_range_succ, if_neg (lt_irrefl _), if_neg (lt_irrefl _), mul_one, add_comm]
    exact congrArg (· + _) (sum_congr rfl fun k m => by rw [if_pos (mem_range.1 m), if_pos (mem_range.1 m)])
  · rw [← y.1] at g
    rw [sum_congr rfl fun k m => by rw [ml_congr fun i l => (g i l k (mem_range.1 m)).1, ml_congr fun i l => (g i l k (mem_range.1 m)).2], sum_range_succ]
    simp only [lt_irrefl, if_false, ml_const, mul_one, ml_En]
    exact (add_comm ..).trans (congrArg _ (sum_congr rfl fun k m => by simp only [if_pos (mem_range.1 m), ml_Bv]; rfl))
theorem ft_downs (d) : ∀ (l : List (Dy ι)) {v C}, (∀ x ∈ l, x.Inv wd Y L ∧ x.Fin (d + 1)) → v = (l.map (·.claim wd Y)).sum + C →
    Ft (fun s _ => ((∀ x ∈ s.1, x.Inv wd Y L ∧ x.Mid d) ∧ s.1.map (·.u) = l.map (·.u)) ∧ s.2 = (s.1.map (·.pend wd Y)).sum + C) (downs d l v) (downsP wd Y d l) (576 * l.length)
  | [], _, _, _, n => .pure ⟨⟨nofun, rfl⟩, n⟩
  | x :: l, _, C, h, n => ((ft_down1 d (h x (.head _)).1 (h x (.head _)).2 (n.trans (add_assoc ..))).bind fun o _ y =>
    (ft_downs d l (C := o.1.pend wd Y + C) (fun z m => h z (.tail _ m)) (y.2.trans (add_left_comm ..))).fin fun _ _ z =>
    ⟨⟨List.forall_mem_cons.2 ⟨y.1.1, z.1.1⟩, congrArg₂ List.cons y.1.2 z.1.2⟩, z.2.trans ((add_left_comm ..).trans (add_assoc ..).symm)⟩).le (by simp; omega)
theorem ft_level (d) {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L ∧ x.Fin (d + 1)) (l4 : l.length ≤ 8)
    (pl : placed ((l.map (·.u)).map fun u => (d == 1 && u.md.fold, u.md.ents[d]!.length))) (n : v = (l.map (·.claim wd Y)).sum) :
    Ft (fun s _ => ((∀ x ∈ s.1, x.Inv wd Y L ∧ x.Fin d) ∧ s.1.map (·.u) = l.map (·.u)) ∧ s.2 = (s.1.map (·.claim wd Y)).sum) (level d l v) (levelP wd Y d l v) 5100 := by
  refine ((ft_downs d l h (n.trans (add_zero _).symm)).along (m := 452) fun s _ ⟨⟨a, us⟩, b⟩ => ?_).le (by omega)
  rw [← us, List.map_map, ← List.map_congr_left (f := fun x => (d == 1 && x.u.md.fold, x.T.size)) fun x m => by rw [(a x m).2.2.1]; rfl] at pl
  replace pl := of_decide_eq_true pl
  dsimp only at pl ⊢
  generalize places _ = p at pl ⊢
  rw [List.zipIdx_map, List.map_map, List.pairwise_map, List.forall_mem_map] at pl
  have t1 : (s.1.zipIdx.map fun z => {z.1 with off := p.1[z.2]!}).Pairwise Dy.Apart := List.pairwise_map.2 pl.1
  have t2 : ∀ x ∈ s.1.zipIdx.map fun z => ({z.1 with off := p.1[z.2]!} : Dy ι), x.off + x.T.size ≤ p.2.1 := List.forall_mem_map.2 pl.2.1
  generalize e : s.1.zipIdx.map _ = l' at t1 t2 ⊢
  have a : ∀ x ∈ l', x.Inv wd Y L ∧ x.Mid d := e ▸ List.forall_mem_map.2 fun z m =>
    have := a _ (List.fst_mem_of_mem_zipIdx m); ⟨⟨this.1.1, this.1.2, this.1.3, this.1.4, this.1.5⟩, this.2⟩
  replace b : s.2 = (l'.map (·.pend wd Y)).sum := by
    rw [← e, List.map_map]; rwa [add_zero, ← List.zipIdx_map_fst 0 s.1, List.map_map] at b
  replace us : l'.map (·.u) = l.map (·.u) := by rw [← e, List.map_map]; rwa [← List.zipIdx_map_fst 0 s.1, List.map_map] at us
  refine .test (decide_eq_true ⟨t1, t2⟩) ?_
  split_ifs with z
  · exact .pure ⟨⟨fun x m => ⟨(a x m).1, (a x m).2.1, (a x m).2.2.2.imp fun _ y => ⟨y.1, y.2.2⟩⟩, us⟩, b.trans (lcongr fun x m => by
      rw [Dy.pend, Tv, show x.T.size = 0 by have := t2 x m; omega, sum_range_zero, add_zero])⟩
  let A := fun (x : Dy ι) (j : ℕ) => x.u.Xr wd Y x.r x.T[j]!.1
  let B := fun (x : Dy ι) (j : ℕ) => Bv x.T[j]!.2 (x.u.Xr wd Y x.r)
  have mv := fun (U V : V) x m => give_mv (X := x.u.Xr wd Y x.r) (fun i y => (congrArg _ (funext fun k => ((a x m).1.sat k).out i y)).trans (ml_const _ 0))
    U V x.off x.T x.o (a x m).1.size
  refine ((ft_cross (l'.map (·.claim wd Y)).sum _ _ 1 _ (fun q => (l'.map (seg A q)).sum) (fun q => (l'.map (seg B q)).sum) _ _ (tab_size ..) (fun q m => ?_) one_ne_zero pl.2.2.2 (b.trans ?_)).fin
    fun w _ y => ⟨⟨List.forall_mem_map.2 fun x m => have := (a x m).1; ⟨⟨this.1, this.2, this.3, (mv _ _ x m).1, this.5⟩, (a x m).2.1,
      (a x m).2.2.2.imp fun _ y => ⟨y.1.give y.2.1 _ _ _, y.2.2⟩⟩, by rw [List.map_map]; exact us⟩, y.trans ?_⟩).le (by omega)
  · rw [tab_get _ m, tab_get _ m, lsum_eq, lsum_eq, List.map_map, List.map_map]
    exact ⟨lcongr fun x m => (ab_seg (a x m).1 q).1, lcongr fun x m => (ab_seg (a x m).1 q).2⟩
  · rw [one_mul, seg_sum _ _ _ t2, add_comm, ← List.sum_map_add]
    exact lcongr fun x m => congrArg _ (sum_congr rfl fun j k => by rw [seg_own A (mem_range.1 k) l' t1 m])
  · rw [seg_sum _ _ _ t2, seg_sum _ _ _ t2, add_comm, ← List.sum_map_add, ← List.sum_map_add, List.map_map]
    exact lcongr fun x m => ((mv _ _ x m).2.trans (by rw [sum_add_distrib]; rfl)).symm
theorem ft_levels : ∀ d {l : List (Dy ι)} {v}, (∀ x ∈ l, x.Inv wd Y L ∧ x.Fin d) → l.length ≤ 8 →
    (∀ e < d, placed ((l.map (·.u)).map fun u => (e == 1 && u.md.fold, u.md.ents[e]!.length))) → v = (l.map (·.claim wd Y)).sum →
    Ft (fun s _ => (∀ x ∈ s.1, x.Inv wd Y L ∧ x.Fin 0) ∧ s.2 = (s.1.map (·.claim wd Y)).sum) (levels d l v) (levelsP wd Y d l v) (5100 * d)
  | 0, _, _, h, _, _, n => .pure ⟨h, n⟩
  | d + 1, _, _, h, l, p, n => ((ft_level d h l (p d d.lt_succ_self) n).along fun _ _ y => ft_levels d y.1.1
    (by simpa using (congrArg List.length y.1.2).trans_le (by simpa using l)) (fun e m => y.1.2 ▸ p e (by omega)) y.2).le (by omega)
theorem ft_last {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L ∧ x.Fin 0) (n : v = (l.map (·.claim wd Y)).sum) : Ft (fun a _ => Claim Y L a) (last wd L l v) (lastP Y L l) (18 * L) := by
  have t : ∀ x ∈ l, x.done := fun x m => List.all_eq_true.2 fun w y => by
    obtain ⟨-, s, sp, f⟩ := (h x m).2
    have := List.all_eq_true.1 f w (sp.1 ▸ y)
    cases e : s[w]!
    · simp [sp.2 w e]
    · simp only [sims, e, Bool.not_true, Bool.false_or] at this
      rw [Bool.or_assoc, Un.pub, this, Bool.or_true]
  refine .test (List.all_eq_true.2 t) ?_
  have p := Nat.two_pow_pos L
  have u := fun β => Mv.fold (fun U x m => wts_mv β (h x m).1 U) _ (Array.size_replicate (n := 2 ^ L * 3200) (v := (0 : F)))
  dsimp only [lastP]
  generalize List.foldl _ _ l = U at u ⊢
  have e : ∀ β, ∑ n ∈ range (2 ^ L * 3200), U[n]! * β (n % 2 ^ L) (n / 2 ^ L / 64) (n / 2 ^ L % 64) = (l.map (·.Φ β)).sum := fun β => by
    rw [← zero_add (List.sum _), ← En_zero, ← (u β).2, En, (u β).1]; exact sum_congr rfl fun n m => by rw [if_pos (mem_range.1 m)]
  refine (ft_ips (io := id) (oi := id) (fun _ => rfl) 3200 L 0 _ _ _ (u Y).1 (tab_size ..) ?_).bind (m := 0) fun s w ⟨y1, _, y3, y4⟩ => .pure ⟨y1, y3.trans ?_⟩
  · rw [sum_congr rfl fun n m => by rw [tab_get _ (mem_range.1 m)], e, n, lsum_eq, ← List.sum_map_add]
    exact lcongr fun x m => by rw [claim_eq (h x m).1 (t x m), add_right_comm, aa, zero_add]
  · have := forms (fun q z => ml s.1 (Y · q z)) (l.map (·.form (eqL s.1))) (m := 25) (k := 1600) (k' := 3200) (by norm_num) (by norm_num)
    rw [List.map_map, Function.comp_def, lcongr fun x m => form_eq (h x m).1.wf (eqL s.1) fun q z => ml s.1 (Y · q z)] at this
    simp only [List.toList_toArray]
    rw [← this, ← e, sum_mul_range]
    refine sum_congr rfl fun j m => ?_
    have b : ∀ c < 2 ^ L, 2 ^ L * j + c < 2 ^ L * 3200 := fun c l => (Nat.add_lt_add_left l _).trans_le (Nat.mul_le_mul_left _ (mem_range.1 m))
    rw [(y4 j (mem_range.1 m)).1, (y4 j (mem_range.1 m)).2, fo, fo, sum_mul]
    simp only [List.getElem!_toArray]
    refine sum_congr rfl fun c l => ?_
    rw [mem_range] at l
    rw [mod_of l, div_of l, eqL_get (y1 ▸ l), ml_apply, y1, mul_comm (eqN ..), mul_assoc]
    exact congrArg (_ * ·) (congrArg _ (sum_congr rfl fun c l => by rw [tab_get _ (b c (mem_range.1 l)), mod_of (mem_range.1 l), div_of (mem_range.1 l)]))
theorem ft_front {W} (wl : WLin wd W) {gs : List (Grp ι)} (k : ∀ g ∈ gs, g.G.Wf ∧ (g.G.clean true ∧ g.G.clean false) ∧ lg g.G.P.nr ≤ 16 ∧ lg g.its.size ≤ 13)
    (n2 : gs.length ≤ 4) (sh : shape (gs.flatMap fun g => g.G.mods g.its.size)) (si : sites gs ≤ 2 ^ L)
    (ok : ∀ g ∈ gs, ∀ j < g.G.P.nr, ∀ i, g.R W Y g.its g.c j i = 0) : Ft (fun a _ => Claim Y L a) (front wd gs L) (frontY wd Y gs L) (16 + (5100 * 5 + 18 * L)) := by
  have h1 := maxL_le (l := gs.map fun g => lg g.G.P.nr) (List.forall_mem_map.2 fun g m => (k g m).2.2.1)
  have h2 := maxL_le (l := gs.map fun g => lg g.its.size) (List.forall_mem_map.2 fun g m => (k g m).2.2.2)
  have h3 : lg gs.length ≤ 2 := by revert n2; generalize gs.length = n; intro; interval_cases n <;> decide
  unfold front frontY
  generalize maxL _ = RB at h1 ⊢
  generalize maxL _ = IB at h2 ⊢
  generalize lg gs.length = GB at h3 ⊢
  refine .test (decide_eq_true (by omega)) (.round ⟨by decide, by omega, Nat.zero_le _⟩ fun co _ _ => ?_)
  have u := fun g y a => units_ok Y wl (k g y).1 (pwt (co[·]!) 1 RB) a (r := (List.range (lg g.its.size)).map (co[RB + GB + ·]!))
    (by simpa using le_lg _) ((le_maxL (List.mem_map_of_mem (f := fun g => g.c + g.len) y)).trans si)
  have f := fun g y a => units_fin (wd := wd) g (k g y).2.1 (pwt (co[·]!) 1 RB) a (r := (List.range (lg g.its.size)).map (co[RB + GB + ·]!))
    (by have := (k g y).2.2.2; simp; omega)
  dsimp only
  generalize e : gs.zipIdx.flatMap _ = l
  have md : (l.map (·.u)).map (·.md) = gs.flatMap fun g => g.G.mods g.its.size := by
    rw [← e, List.map_flatMap, List.map_flatMap, List.flatMap_congr fun z y => (f _ (List.fst_mem_of_mem_zipIdx y) _).2,
      ← List.flatMap_map (f := Prod.fst) (g := fun g : Grp ι => g.G.mods g.its.size), List.zipIdx_map_fst]
  refine (ft_levels 5 (e ▸ List.forall_mem_flatMap.2 fun z y x m => ⟨(u _ (List.fst_mem_of_mem_zipIdx y) _).1 x m, (f _ (List.fst_mem_of_mem_zipIdx y) _).1 x m⟩)
    ?_ (fun d m => ?_) ?_).along fun s _ y => ft_last y.1 y.2
  · have := congrArg List.length md
    have b : ∀ g : Grp ι, (g.G.mods g.its.size).length ≤ 2 := fun g => by unfold mods; split <;> simp; omega
    rw [List.length_map, List.length_map] at this
    have c : ∀ l : List (Grp ι), (l.flatMap fun g => g.G.mods g.its.size).length ≤ 2 * l.length := fun l => by
      induction l with
      | nil => rfl
      | cons g l i => have := b g; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := c gs
    omega
  · have := List.all_eq_true.1 sh d (List.mem_range.2 m)
    rwa [← md, List.map_map] at this
  · rw [← e, flat_sum, lcongr fun z y => (u _ (List.fst_mem_of_mem_zipIdx y) _).2]
    exact (List.sum_eq_zero (List.forall_mem_map.2 fun z y => sum_eq_zero fun j m => by
      rw [show z.1.R W Y z.1.its z.1.c j = fun _ => 0 from funext (ok _ (List.fst_mem_of_mem_zipIdx y) j (mem_range.1 m)), ml_const, mul_zero])).symm
/-- Groups on up to four programs, of up to 8,192 items whose rows vanish at their sites. -/
theorem frontF {W} (wl : WLin wd W) {Ps} (c : covers Ps) (n4 : Ps.length ≤ 4) {gs : List (Grp ι)} (sub : (gs.map (·.G)).Sublist Ps) (n : ∀ g ∈ gs, g.its.size ≤ 8192) (In : ℕ → St)
    (ok : ∀ g ∈ gs, ∀ i (l : i < g.its.size), Item0 W g.G g.its[i] In (g.c + i * g.s)) : FrontF (sites gs) (front wd gs) (frontP wd gs In) In := fun l _ l21 si => by
  rw [frontP, show (fun c q z => _) = fun c q z => F.ofBool (ubit (if q % 2 = 1 then perm (In c) else In c)[q / 2]! z) from funext fun c => by
    by_cases x : c < 2 ^ l; exacts [by simp only [if_pos x, tab_get _ x], by simp only [if_neg x]]]
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c
  refine ((ft_front (Y := fun c q z => .ofBool (ubit (if q % 2 = 1 then perm (In c) else In c)[q / 2]! z)) wl (fun g m => have := c.1 _ (sub.subset (List.mem_map_of_mem m))
    ⟨wf_of this.1.1, this.1.2, this.2, lg_eq _ ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 (n g m)⟩) (by simpa using sub.length_le.trans n4) (c.2 _ (mem_shapes sub)) si
    fun g m j y i => ?_).le (by omega)).mono ?_
  · rw [Grp.R]
    by_cases b : i < g.its.size
    · rw [Array.getElem?_eq_getElem b]
      refine Eq.trans (congrArg (g.G.P.row _ · _ _) (funext₂ fun l z => ?_)) (ok g m i b j y)
      rw [xs, Nat.mod_mod_of_dvd _ (by decide), show l % 50 / 2 = l / 2 % 25 by omega]; rfl
    · rw [Array.getElem?_eq_none (by omega)]; rfl
  · rintro a _ ⟨rfl, y⟩
    refine ⟨((fun i => a.r[i.1]!, ∑ n, (a.UF[eno n]! • LinearMap.proj (.inl n) + a.UB[eno n]! • LinearMap.proj (.inr n))), a.v),
      ⟨rfl, by ext <;> simp, fun n => by simp [Pi.single_apply]; exact ⟨rfl, rfl⟩⟩, y.trans ?_⟩
    have e : ∀ t : ℕ → KN ⊕ KN → F, ∀ n, mle (fun c => t (Nat.ofBits c)) (fun i : Fin a.r.size => a.r[i.1]!) n = ml a.r.toList (t · n) := fun t n =>
      Eq.trans (by simp [mle]) (ml_mle (ξ := fun i : Fin a.r.size => a.r[i.1]!) rfl (fun i => by simp [getElem!_def]) (t · n))
    simp only [sum_vec, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, e fun c => Seal.up F (ioB (In c))]
    refine sum_congr rfl fun n _ => ?_
    have := n.2.2.2
    simp only [show eno n / 64 = lno n by unfold eno; omega, show eno n % 64 = n.2.2 by unfold eno; omega, show (2 * lno n + 1) % 2 = 1 by omega,
      show (2 * lno n + 1) / 2 = lno n by omega, show ¬ 2 * lno n % 2 = 1 by omega, show 2 * lno n / 2 = lno n by omega, if_true, if_false, ofBool_eq]
    rfl
end ByteValidator.SealFront
#print axioms ByteValidator.SealFront.frontF
