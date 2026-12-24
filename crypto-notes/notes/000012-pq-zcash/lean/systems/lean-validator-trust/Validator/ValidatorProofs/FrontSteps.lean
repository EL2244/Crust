import Validator.ValidatorProofs.FrontClaims
/-! Two steps that follow the front. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels Prog
variable {ι : Type} (wd : ι → V → Array V) (Y : ℕ → ℕ → ℕ → F) (L : ℕ)
/-- The lanes of a record whose calls start at site c. -/
def xs (β : ℕ → ℕ → ℕ → F) (c l z : ℕ) : F := β (c + l / 50) (l % 50) z
def Un.Xt (u : Un ι) (i : ℕ) : ℕ → F := u.its[i]?.elim 0 fun t => u.G.X (xs Y (u.c + i * u.s)) (word (wd t u.nu))
noncomputable def Un.Xr (u : Un ι) (r : List F) (w : ℕ) : F := ml r (u.Xt wd Y · w)
noncomputable def Dy.claim (x : Dy ι) : F := En x.o (x.u.Xr wd Y x.r)
noncomputable def Dy.pend (x : Dy ι) : F := x.claim wd Y + Tv x.T (x.u.Xr wd Y x.r)
structure Dy.Inv (x : Dy ι) : Prop where
  wf : x.u.G.Wf
  sat : ∀ i, x.u.G.Sat x.u.al (x.u.Xt wd Y i)
  site : ∀ i < x.u.its.size, x.u.c + i * x.u.s + x.u.G.P.ncall ≤ 2 ^ L
  size : x.o.size = x.u.G.size
  len : x.u.its.size ≤ 2 ^ x.r.length
variable {wd Y L}
theorem ml_En (r o) (X : ℕ → ℕ → F) : ml r (fun i => En o (X i)) = En o fun w => ml r (X · w) := ml_sum ..
theorem ml_add (r) (a b : ℕ → F) : ml r (fun i => a i + b i) = ml r a + ml r b := map_add (ml r) a b
theorem ml_mul (r c) (a : ℕ → F) : ml r (fun i => c * a i) = c * ml r a := map_smul (ml r) c a
theorem ml_Bv (r) (X : ℕ → ℕ → F) : ∀ t, ml r (fun i => Bv t (X i)) = Bv t fun w => ml r (X · w)
  | [] => ml_const r 0
  | z :: t => (ml_add r (fun i => z.2 * X i z.1) _).trans (congrArg₂ _ (ml_mul ..) (ml_Bv r X t))
theorem Un.live (u : Un ι) {r : List F} (h : u.its.size ≤ 2 ^ r.length) {f : (ℕ → F) → F} (z : f 0 = 0) {g : ℕ → F}
    (e : ∀ i (l : i < u.its.size), f (u.G.X (xs Y (u.c + i * u.s)) (word (wd u.its[i] u.nu))) = g i) :
    ml r (fun i => f (u.Xt wd Y i)) = ∑ i ∈ range u.its.size, (eqL r)[i]! * g i := by
  rw [← ml_live h]
  refine congrArg _ (funext fun i => ?_)
  rw [Un.Xt]; split
  exacts [by rw [Array.getElem?_eq_getElem ‹_›]; exact e i _, by rw [Array.getElem?_eq_none (by omega)]; exact z]
theorem ok_down1 (d) {x : Dy ι} {v C} (h : x.Inv wd Y L) (n : v ≠ x.claim wd Y + C) :
    Ok (down1 d x v) fun s => s.1.Inv wd Y L ∧ s.2 ≠ s.1.pend wd Y + C := by
  obtain ⟨u, o, r, _, _⟩ := x
  obtain ⟨wf, st, si, sz, ln⟩ := h
  dsimp only [down1] at *
  generalize e1 : List.foldl _ o _ = o1
  generalize e2 : u.G.take _ _ _ _ = t
  have mv := fun i => ((Mv.fold (l := u.md.sums[d]!) (fun o z _ => (st i).expand wf o z) o).trans
    ((Mv.acc (st i).out _ u.G.n o1[u.G.n]!).trans ((st i).take u.md.ents[d]! _ #[]))) sz
  simp only [e1, e2] at mv
  have b : Bil (fun i => En t.1 (u.Xt wd Y i) + Tv t.2 (u.Xt wd Y i) + C) fun r => En t.1 (u.Xr wd Y r) + Tv t.2 (u.Xr wd Y r) + C :=
    ((((Bil.lin _).congr (fun _ => rfl) fun r => (ml_En r _ _).symm).add (.sum _ fun j _ => (Bil.mul (u.Xt wd Y · t.2[j]!.1)
      fun i => Bv t.2[j]!.2 (u.Xt wd Y i)).congr (fun _ => rfl) fun r => congrArg _ (ml_Bv r _ _).symm)).add (.const C))
  have n' : v + o1[u.G.n]! * ByteValidator.sum u.its.size ((eqL r)[·]!) ≠ ml r fun i => En t.1 (u.Xt wd Y i) + Tv t.2 (u.Xt wd Y i) + C := by
    refine ne_add (n.trans_eq ?_)
    have := u.live (wd := wd) (Y := Y) ln (f := (· u.G.n)) rfl (g := fun _ => 1) fun _ _ => X_n _ _
    simp only [mul_one] at this
    rw [sum_eq, ← this, ml_add, ml_const, ← add_assoc, ← ml_mul, ← ml_add]
    refine congrArg (· + C) ((ml_En _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))
    rw [(mv i).2, show Tv #[] _ = 0 from rfl]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
    rw [add_assoc, add_assoc, aa, add_zero, add_left_comm, aa, add_zero]
  split_ifs with z
  · refine .pure ⟨⟨wf, st, si, (mv 0).1, ln⟩, n'.trans_eq ?_⟩
    simp only [Dy.pend, Tv, z, sum_range_zero, add_zero, ml_add, ml_const, ml_En]; rfl
  · exact (b.eqs r n').bind fun s y => .pure ⟨⟨wf, st, si, (mv 0).1, y.1 ▸ ln⟩, y.2⟩
theorem ok_downs (d) : ∀ (l : List (Dy ι)) {v C}, (∀ x ∈ l, x.Inv wd Y L) → v ≠ (l.map (·.claim wd Y)).sum + C →
    Ok (downs d l v) fun s => (∀ x ∈ s.1, x.Inv wd Y L) ∧ s.2 ≠ (s.1.map (·.pend wd Y)).sum + C
  | [], _, _, h, n => .pure ⟨h, n⟩
  | x :: l, _, C, h, n => (ok_down1 d (h x (.head _)) (n.trans_eq (add_assoc ..))).bind fun o y =>
    (ok_downs d l (C := o.1.pend wd Y + C) (fun z m => h z (.tail _ m)) (y.2.trans_eq (add_left_comm ..))).bind fun _ z =>
    .pure ⟨List.forall_mem_cons.2 ⟨y.1, z.1⟩, z.2.trans_eq ((add_left_comm ..).trans (add_assoc ..).symm)⟩
def seg (a : Dy ι → ℕ → F) (q : ℕ) (x : Dy ι) : F := if x.off ≤ q ∧ q < x.off + x.T.size then a x (q - x.off) else 0
theorem seg_sum (a : Dy ι → ℕ → F) (u : ℕ → F) {n} : ∀ l : List (Dy ι), (∀ x ∈ l, x.off + x.T.size ≤ n) →
    ∑ q ∈ range n, u q * (l.map (seg a q)).sum = (l.map fun x => ∑ j ∈ range x.T.size, u (x.off + j) * a x j).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, seg_sum a u l fun y m => h y (.tail _ m)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (h x (.head _))
    rw [sum_range_add, sum_range_add, sum_eq_zero fun q m => by rw [seg, if_neg (by simp at m; omega), mul_zero],
      sum_eq_zero (s := range k) fun q m => by rw [seg, if_neg (by omega), mul_zero], zero_add, add_zero,
      sum_congr rfl fun q m => by rw [seg, if_pos (by simp at m; omega), Nat.add_sub_cancel_left]]
theorem seg_own (a : Dy ι → ℕ → F) {x : Dy ι} {j} (h : j < x.T.size) : ∀ l : List (Dy ι), l.Pairwise Dy.Apart → x ∈ l →
    (l.map (seg a (x.off + j))).sum = a x j
  | y :: l, .cons p t, m => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [List.sum_eq_zero (List.forall_mem_map.2 fun z k => by rw [seg, if_neg (by have := p z k; unfold Dy.Apart at this; omega)]), seg,
        if_pos (by omega), Nat.add_sub_cancel_left, add_zero]
    · rw [seg_own a h l t m, seg, if_neg (by have := p x m; unfold Dy.Apart at this; omega), zero_add]
theorem ok_level (d) {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L) (n : v ≠ (l.map (·.claim wd Y)).sum) :
    Ok (level d l v) fun s => (∀ x ∈ s.1, x.Inv wd Y L) ∧ s.2 ≠ (s.1.map (·.claim wd Y)).sum := by
  refine (ok_downs d l h (n.trans_eq (add_zero _).symm)).bind fun s ⟨a, b⟩ => ?_
  dsimp only
  generalize places _ = p
  generalize e : s.1.zipIdx.map _ = l
  have a : ∀ x ∈ l, x.Inv wd Y L := e ▸ List.forall_mem_map.2 fun z m =>
    have := a _ (List.fst_mem_of_mem_zipIdx m); ⟨this.1, this.2, this.3, this.4, this.5⟩
  replace b : s.2 ≠ (l.map (·.pend wd Y)).sum := by
    rw [← e, List.map_map]; rwa [add_zero, ← List.zipIdx_map_fst 0 s.1, List.map_map] at b
  refine .test fun t => ?_
  obtain ⟨t1, t2⟩ := of_decide_eq_true t
  split_ifs with z
  · exact .pure ⟨a, b.trans_eq (lcongr fun x m => by rw [Dy.pend, Tv, show x.T.size = 0 by have := t2 x m; omega, sum_range_zero, add_zero])⟩
  let A := fun (x : Dy ι) (j : ℕ) => x.u.Xr wd Y x.r x.T[j]!.1
  let B := fun (x : Dy ι) (j : ℕ) => Bv x.T[j]!.2 (x.u.Xr wd Y x.r)
  have mv := fun (U V : V) x m => give_mv (X := x.u.Xr wd Y x.r) (fun i y => (congrArg _ (funext fun k => ((a x m).sat k).out i y)).trans (ml_const _ 0))
    U V x.off x.T x.o (a x m).size
  refine (ok_cross _ _ (fun q => (l.map (seg A q)).sum) (fun q => (l.map (seg B q)).sum) (Λ := (l.map (·.claim wd Y)).sum) (b.trans_eq ?_)).bind
    fun w y => .pure ⟨List.forall_mem_map.2 fun x m => have := a x m; ⟨this.1, this.2, this.3, (mv _ _ x m).1, this.5⟩, y.trans_eq ?_⟩
  · rw [seg_sum _ _ _ t2, add_comm, ← List.sum_map_add]
    exact lcongr fun x m => congrArg _ (sum_congr rfl fun j k => by rw [seg_own A (mem_range.1 k) l t1 m])
  · rw [seg_sum _ _ _ t2, seg_sum _ _ _ t2, add_comm, ← List.sum_map_add, ← List.sum_map_add, List.map_map]
    exact lcongr fun x m => ((mv _ _ x m).2.trans (by rw [sum_add_distrib]; rfl)).symm
theorem ok_levels : ∀ d {l : List (Dy ι)} {v}, (∀ x ∈ l, x.Inv wd Y L) → v ≠ (l.map (·.claim wd Y)).sum →
    Ok (levels d l v) fun s => (∀ x ∈ s.1, x.Inv wd Y L) ∧ s.2 ≠ (s.1.map (·.claim wd Y)).sum
  | 0, _, _, h, n => .pure ⟨h, n⟩
  | d + 1, _, _, h, n => (ok_level d h n).bind fun _ y => ok_levels d y.1 y.2
def Dy.Φ (x : Dy ι) (β : ℕ → ℕ → ℕ → F) : F := ∑ i ∈ range x.u.its.size, (eqL x.r)[i]! *
  ∑ w ∈ range x.o.size, x.o[w]! * (x.u.G.vw w).elim 0 (x.u.G.view (xs β (x.u.c + i * x.u.s)))
theorem sum_filter_list {α : Type} (p : α → Bool) (f : α → F) (l : List α) : ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l i => rw [List.filter_cons]; split <;> simp [*]
theorem claim_eq {x : Dy ι} (h : x.Inv wd Y L) (d : x.done) : x.claim wd Y = x.pubs wd + x.Φ Y := by
  let P := fun (t : ι) => ∑ w ∈ range x.o.size, if x.u.pub w then x.o[w]! * word (wd t x.u.nu) (PFile.key x.u.G.fw w x.u.G.P.W[w]!) else 0
  have e : x.pubs wd = ∑ i ∈ range x.u.its.size, (eqL x.r)[i]! * x.u.its[i]?.elim 0 P := by
    unfold Dy.pubs
    split_ifs with b
    · exact (sum_eq_zero fun i _ => by cases x.u.its[i]? <;> simp_all [P, Un.pub]).symm
    · refine (dot_eq ..).trans (sum_congr rfl fun i m => congrArg _ ?_)
      rw [getElem!_def, Array.map_map, Array.getElem?_map, Array.getElem?_eq_getElem (mem_range.1 m)]
      exact (lsum_eq _ _).trans (by rw [List.map_map, sum_filter_list]; rfl)
  rw [e, Dy.Φ, ← sum_add_distrib]
  simp only [← mul_add]
  refine (ml_En ..).symm.trans (x.u.live h.len (f := En x.o) (by simp [En]) fun i l => ?_)
  rw [Array.getElem?_eq_getElem l, Option.elim_some, ← sum_add_distrib]
  refine sum_congr rfl fun w m => ?_
  have := List.all_eq_true.1 d w (List.mem_range.2 (mem_range.1 m))
  by_cases p : x.u.pub w
  · have q := p
    simp only [Un.pub, Bool.and_eq_true, decide_eq_true_eq] at q
    rw [if_pos p, X_pub _ _ q.2, show x.u.G.vw w = none from (if_pos q.1.2).trans (if_neg (by omega)), Option.elim_none, mul_zero, add_zero]
  · rw [if_neg p, zero_add]
    cases v : x.u.G.vw w
    exacts [by simp_all, congrArg _ (X_view _ _ v)]
variable (L) in
def Sm (t : F) (g : List F → F) : Prop := ∃ f, Bil f g ∧ t = ∑ c ∈ range (2 ^ L), f c
theorem Sm.zero : Sm L 0 fun _ => 0 := ⟨_, .const 0, by simp⟩
theorem Sm.add {t t' g g'} : Sm L t g → Sm L t' g' → Sm L (t + t') fun r => g r + g' r :=
  fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by rw [b, d, sum_add_distrib]⟩
theorem Sm.smul {t g} (c) : Sm L t g → Sm L (c * t) (c * g ·) := fun ⟨_, a, b⟩ => ⟨_, a.smul c, by rw [b, mul_sum]⟩
theorem Sm.list {α : Type} {t : α → F} {g : α → List F → F} : ∀ l : List α, (∀ a ∈ l, Sm L (t a) (g a)) → Sm L (l.map t).sum fun r => (l.map (g · r)).sum
  | [], _ => .zero
  | a :: l, h => (h a (.head _)).add (list l fun b m => h b (.tail _ m))
theorem Sm.sum {t : ℕ → F} {g : ℕ → List F → F} (n) (h : ∀ a < n, Sm L (t a) (g a)) : Sm L (∑ a ∈ range n, t a) fun r => ∑ a ∈ range n, g a r :=
  list (List.range n) fun a m => h a (List.mem_range.1 m)
theorem Sm.atom {c} (h : c < 2 ^ L) (B : ℕ → F) : Sm L (B c) fun r => (eqL r)[c]! * ml r B :=
  ⟨_, (Bil.mul (fun i => if c = i then 1 else 0) B).congr (fun _ => rfl) fun r => congrArg (· * _) (by
    simp only [ml_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split; exacts [eqL_get ‹_›, get_ge (by simp [eqL]; omega)]), by simp [h]⟩
theorem sm_Φ {x : Dy ι} (h : x.Inv wd Y L) : Sm L (x.Φ Y) fun r => x.Φ fun c q z => (eqL r)[c]! * ml r (Y · q z) := by
  refine .sum _ fun i l => .smul _ (.sum _ fun w _ => .smul _ ?_)
  cases v : x.u.G.vw w
  · exact .zero
  have k := h.wf.ln _ _ v
  have a : ∀ {ls : List ℕ} z, (∀ l ∈ ls, l = NOL ∨ l / 50 < x.u.G.P.ncall) → Sm L (ls.map (lbit (xs Y (x.u.c + i * x.u.s)) · z)).sum
      fun r => (ls.map (lbit (xs (fun c q z => (eqL r)[c]! * ml r (Y · q z)) (x.u.c + i * x.u.s)) · z)).sum := fun z k => .list _ fun y m => by
    unfold lbit; split
    exacts [.zero, .atom (by have := h.site i l; have := (k y m).resolve_left ‹_›; omega) (Y · (y % 50) z)]
  simp only [Option.elim_some, view, viewOf, sum_eq, lsum_eq]
  exact (Sm.sum _ fun z _ => (a z fun l m => k l (List.mem_append_left _ m)).smul _).add
    (.sum _ fun z _ => (a z fun l m => k l (List.mem_append_right _ m)).smul _)
theorem form_eq {x : Dy ι} (k : x.u.G.Wf) (E : V) (y : ℕ → ℕ → F) :
    ∑ n ∈ range 3200, (x.form E)[n]! * y (n / 64) (n % 64) = x.Φ fun c q z => E[c]! * y q z := by
  unfold Dy.form
  dsimp only
  generalize eE : tab x.u.G.P.ncall _ = Em
  let h := fun s => ∑ z ∈ range 64, (x.u.G.P.img (s / 100))[64 * (s / 50 % 2) + z]! * y (s % 50) z
  have out : ∀ s, 100 * (x.u.G.P.mp.size + 1) ≤ s → h s = 0 := fun s l => sum_eq_zero fun z _ => by
    rw [PFile.img, if_neg (by omega), getElem!_neg x.u.G.P.mp _ (by omega), get_ge (Nat.zero_le _), zero_mul]
  have ln : ∀ m f c (ls : List ℕ) T, f < 2 → (∀ l ∈ ls, l = NOL ∨ l / 50 < x.u.G.P.ncall) → Mv _ h T (lanes Em (100 * m + 50 * f) c ls T)
      (c * ∑ i ∈ range x.u.its.size, (eqL x.r)[i]! * ∑ z ∈ range 64, (x.u.G.P.img m)[64 * f + z]! *
        (ls.map (lbit (xs (fun c q z => E[c]! * y q z) (x.u.c + i * x.u.s)) · z)).sum) := fun m f c ls T lf hl => by
    refine (Mv.fold (d := fun l => c * ∑ i ∈ range x.u.its.size, (eqL x.r)[i]! * ∑ z ∈ range 64, (x.u.G.P.img m)[64 * f + z]! *
      lbit (xs (fun c q z => E[c]! * y q z) (x.u.c + i * x.u.s)) l z) (fun T l t => ?_) T).congr ?_
    · unfold lbit; split
      · exact Mv.refl.congr (by simp)
      · refine (Mv.acc out _ _ _).congr ?_
        rw [← eE, tab_get _ ((hl l t).resolve_left ‹_›), sum_eq, mul_assoc, sum_mul]
        simp only [h, xs, show (100 * m + 50 * f + l % 50) / 100 = m by omega, show (100 * m + 50 * f + l % 50) / 50 % 2 = f by omega,
          show (100 * m + 50 * f + l % 50) % 50 = l % 50 by omega, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · clear hl; induction ls <;> simp [mul_add, sum_add_distrib, *]
  generalize eT : List.foldl _ _ _ = T
  have mv : Mv (100 * (x.u.G.P.mp.size + 1)) h _ T _ := eT ▸ Mv.fold (d := fun w => ∑ i ∈ range x.u.its.size, (eqL x.r)[i]! *
    (x.o[w]! * (x.u.G.vw w).elim 0 (x.u.G.view (xs (fun c q z => E[c]! * y q z) (x.u.c + i * x.u.s))))) (fun T w _ => by
      cases v : x.u.G.vw w
      · exact Mv.refl.congr (by simp)
      · have k := k.ln _ _ v
        refine ((ln _ 0 _ _ T two_pos fun l m => k l (List.mem_append_left _ m)).trans (ln _ 1 _ _ _ one_lt_two
          fun l m => k l (List.mem_append_right _ m))).congr ?_
        simp only [Option.elim_some, view, viewOf, sum_eq, lsum_eq, ← mul_add, ← sum_add_distrib, mul_left_comm _ x.o[w]!, ← mul_sum,
          mul_zero, zero_add, mul_one]) _
  obtain ⟨s, e⟩ := mv Array.size_replicate
  rw [En_zero, zero_add, sum_range_list, sum_comm] at e
  simp only [← mul_sum] at e
  refine Eq.trans ?_ e
  rw [En, s, show 100 * (x.u.G.P.mp.size + 1) = 50 * (2 * (x.u.G.P.mp.size + 1)) by omega, sum_mul_range, sum_comm, sum_mul_range 64 _ 50]
  refine sum_congr rfl fun q a => ?_
  simp only [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z b => ?_
  rw [mem_range] at a b
  rw [tab_get _ (by omega), sum_eq, sum_mul, mod_of b, div_of b]
  refine sum_congr rfl fun m _ => ?_
  rw [mod_of a, div_of a, show (50 * m + q) / 100 = m / 2 by omega]
  split
  · simp [*]
  · ring
theorem halves (u : ℕ → F) (y : ℕ → ℕ → F) (m) : ∑ n ∈ range (128 * m), u n * y (n / 64) (n % 64) = ∑ n ∈ range (64 * m),
    (u (128 * (n / 64) + 64 + n % 64) * y (2 * (n / 64) + 1) (n % 64) + u (128 * (n / 64) + n % 64) * y (2 * (n / 64)) (n % 64)) := by
  rw [sum_mul_range, sum_mul_range]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_range_add _ 64 64, add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun z b => ?_
  rw [mem_range] at b
  simp only [mod_of b, div_of b, show (128 * q + z) / 64 = 2 * q by omega, show (128 * q + z) % 64 = z by omega,
    show (128 * q + (64 + z)) / 64 = 2 * q + 1 by omega, show (128 * q + (64 + z)) % 64 = z by omega, add_assoc]
theorem forms (y : ℕ → ℕ → F) (U : List V) {m k k'} (e : k = 64 * m) (e' : k' = 128 * m) : (U.map fun u => ∑ n ∈ range k', u[n]! * y (n / 64) (n % 64)).sum = ∑ n ∈ range k,
    ((tab k fun n => lsum U (·[128 * (n / 64) + 64 + n % 64]!))[n]! * y (2 * (n / 64) + 1) (n % 64) +
      (tab k fun n => lsum U (·[128 * (n / 64) + n % 64]!))[n]! * y (2 * (n / 64)) (n % 64)) := by
  rw [sum_congr (s₁ := range k) rfl fun n m => by rw [tab_get _ (mem_range.1 m), tab_get _ (mem_range.1 m), lsum_eq, lsum_eq,
    ← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add], e', lcongr fun u _ => halves (u[·]!) y m, e]
  induction U with
  | nil => simp
  | cons _ _ i => simp only [List.map_cons, List.sum_cons, i, ← sum_add_distrib]
theorem ok_last {l : List (Dy ι)} {v} (h : ∀ x ∈ l, x.Inv wd Y L) (n : v ≠ (l.map (·.claim wd Y)).sum) :
    Ok (last wd L l v) fun a => a.r.size = L ∧ a.v ≠ ∑ n ∈ range 1600, (a.UF[n]! * ml a.r.toList (Y · (2 * (n / 64) + 1) (n % 64)) +
      a.UB[n]! * ml a.r.toList (Y · (2 * (n / 64)) (n % 64))) := by
  refine .test fun t => ?_
  obtain ⟨f, b, e⟩ := Sm.list l fun x m => sm_Φ (h x m)
  refine (b.sums L 0 (ne_add (n.trans_eq ?_))).bind fun s y => .pure ⟨y.1, y.2.trans_eq ?_⟩
  · rw [← e, lsum_eq, ← List.sum_map_add]
    exact lcongr fun x m => claim_eq (h x m) (List.all_eq_true.1 t x m)
  · have := forms (fun q z => ml s.1 (Y · q z)) (l.map (·.form (eqL s.1))) (m := 25) (k := 1600) (k' := 3200) (by norm_num) (by norm_num)
    rw [List.map_map, Function.comp_def, lcongr fun x m => form_eq (h x m).wf (eqL s.1) fun q z => ml s.1 (Y · q z)] at this
    simp only [List.toList_toArray]
    rw [this]
end ByteValidator.SealFront
