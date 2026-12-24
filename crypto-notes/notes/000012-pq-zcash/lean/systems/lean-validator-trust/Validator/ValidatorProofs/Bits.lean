import Validator.ValidatorProofs.RowsIface
/-! A witness of the inner argument meets the facts of the census, bit by bit. -/
open Polynomial Finset ClaimLayer
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
def tb (N j : ℕ) : F2 := b2 (N.testBit j)
variable (ν : Row → ℕ → F2)
def ev (l : List Atom) : F2 := (l.map fun z => ν z.1 z.2).sum
def Src.ev (j : ℕ) : Src → F2
  | .cp r s => ν r (s + j)
  | .cut r s n => if j < n then ν r (s + j) else 0
  | .bc r s => ν r s
  | .pre r s => ∑ i ∈ range j, ν r (s + i)
  | .nm r s => ν r (s + max j 1)
  | .k w => tb w j
def Holds (f : Fact) : Prop := ∀ j < f.1, (f.2.map (·.ev ν j)).sum = 0
theorem ev_app (a b) : ev ν (a ++ b) = ev ν a + ev ν b := by simp [ev]
theorem ev_flat {α} (l : List α) (f) : ev ν (l.flatMap f) = (l.map fun a => ev ν (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ev_app, ih]; rfl
variable {ν} (h1 : ν .one 0 = 1)
include h1
theorem ev_kat (w b) : ev ν (kat w b) = tb w b := by unfold kat tb; split <;> simp [ev, b2, *]
theorem ev_at (f : Fact) (j) : ev ν (f.at j) = (f.2.map (·.ev ν j)).sum := by
  rw [Fact.at, ev_flat]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  cases s with
  | k w => exact ev_kat h1 _ _
  | cut r s n => simp only [Src.at, Src.ev]; split <;> simp [ev]
  | pre r s => simp only [Src.at, Src.ev, ev, List.map_map]; rfl
  | _ => simp [Src.at, Src.ev, ev]
omit h1
local notation "φ" => algebraMap F2 F
/-- The element with bits β on ZE. -/
noncomputable def B1 : (ℕ → F2) →+ F := .mk' (fun β => ∑ b ∈ range 128, ze b * φ (β b)) fun a b => by simp [mul_add, sum_add_distrib]
theorem B1_apply (β) : B1 β = ∑ b ∈ range 128, ze b * φ (β b) := rfl
theorem B1_zero {β} (h : B1 β = 0) {b} (l : b < 128) : β b = 0 := by
  refine Fintype.linearIndependent_iff.mp ze_li (fun i => β i) ?_ ⟨b, l⟩
  rw [B1_apply, sum_range] at h
  simpa only [Algebra.smul_def, mul_comm, ze] using h
theorem B1_list {α} (l : List α) (f : α → ℕ → F2) : B1 (fun b => (l.map (f · b)).sum) = (l.map fun a => B1 (f a)).sum := by
  induction l with
  | nil => exact map_zero B1
  | cons a l ih => exact (map_add B1 (f a) _).trans (congrArg _ ih)
theorem sum88 (f : ℕ → ℕ → F) : ∀ n, ∑ b ∈ range (8 * n), f (b / 8) (b % 8) = ∑ j ∈ range n, ∑ u ∈ range 8, f j u
  | 0 => rfl
  | n + 1 => by
    rw [mul_add, sum_range_add, sum88 f n, sum_range_succ _ n]
    exact congrArg _ (sum_congr rfl fun u m => by have := mem_range.1 m; congr 1 <;> omega)
def at8 (v b : ℕ) : ℕ := 64 * (b % 8) + 16 * v + b / 8
theorem B1_88 (v) (β : ℕ → F2) : B1 (fun b => β (at8 v b)) = ∑ j ∈ range 16, ∑ u ∈ range 8, ze (8 * j + u) * φ (β (64 * u + 16 * v + j)) := by
  rw [← sum88 _ 16]; simp only [Nat.div_add_mod]; rfl
theorem ite_tb (c : F) (w b) : (if w.testBit b then c else 0) = c * φ (tb w b) := by rw [tb, map_b2]; split <;> simp
theorem img_B1 (w) : img w = B1 (tb w) := sum_congr rfl fun _ _ => ite_tb ..
theorem gd_eq (v w) : gd v w = B1 fun b => tb w (at8 v b) := by rw [B1_88 v (tb w)]; simp only [gd, ite_tb]
theorem map_src (y : ℕ → F2) (l : List ℕ) : (l.map fun n => φ (y n)).sum = φ (l.map y).sum := by rw [map_list_sum, List.map_map]; rfl
theorem patX_eq (l) (y : ℕ → F2) : patX l (fun n => φ (y n)) = B1 fun b => ((srcs l b).map y).sum := by simp only [patX, map_src, B1_apply]
theorem patL_eq (l v) (y : ℕ → F2) : patL l v (fun n => φ (y n)) = B1 fun b => ((srcs l (at8 v b)).map y).sum := by
  rw [B1_88 v fun n => ((srcs l n).map y).sum]; simp only [patL, map_src]
theorem B1_sum (n) (g : ℕ → ℕ → F2) (y : ℕ → F2) : ∑ i ∈ range n, B1 (g i) * φ (y i) = B1 fun b => ∑ i ∈ range n, g i b * y i := by
  simp only [B1_apply, sum_mul, map_sum, mul_sum, map_mul, mul_assoc]; exact sum_comm
theorem sym_eq {z : TT} (h : z.flat = true) {v} (hv : v < 4) (y c : ℕ → F2) : ze z.sh * Sym kp ze (fun n => φ (y n)) (fun n => φ (c n)) z.y v =
    B1 fun b => if z.sh ≤ at8 v b / 64 then pl kp y c z.y (at8 v b / 64 - z.sh) (at8 v b % 64) else 0 := by
  simp only [TT.flat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rw [B1_88 v fun n => if z.sh ≤ n / 64 then pl kp y c z.y (n / 64 - z.sh) (n % 64) else 0, Sym, mul_sum]
  refine sum_congr rfl fun j m => ?_
  have j16 := mem_range.1 m
  have e : ∀ u, (64 * u + 16 * v + j) / 64 = u ∧ (64 * u + 16 * v + j) % 64 = 16 * v + j := fun u => by omega
  simp only [symz, if_pos h.1, ← map_pl, e]
  have z0 : ze 0 = 1 := ze_zero
  rcases h.2 with s | ⟨s, p⟩
  · rw [s, z0, one_mul, mul_sum]
    exact sum_congr rfl fun u m => by rw [← mul_assoc, if_pos u.zero_le]; exact congrArg (· * _) (ze_mul8 j16 (mem_range.1 m))
  · have p' : ∀ u n, u ≠ 0 → u < 8 → pl kp y c z.y u n = 0 := fun u n a b => by
      rw [pl, show u = u - 1 + 1 by omega, p _ (by omega)]; rfl
    rw [sum_eq_single_of_mem 0 (by simp) fun u m n => by rw [p' u _ n (mem_range.1 m), map_zero, mul_zero],
      sum_eq_single_of_mem z.sh (mem_range.2 s) fun u m n => by
        have := mem_range.1 m
        split; exacts [by rw [p' _ _ (by omega) (by omega), map_zero, mul_zero], by rw [map_zero, mul_zero]],
      if_pos le_rfl, Nat.sub_self, z0, one_mul, ← mul_assoc, mul_comm (ze z.sh)]
    exact congrArg (· * _) (ze_mul8 j16 s)
theorem filter_sum {α M} [AddCommMonoid M] (l : List α) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons]; split <;> simp [*]
theorem nat_all {n : ℕ} {f : ∀ i, i < n → Bool} : n.all f = true ↔ ∀ i h, f i h = true := by
  simp [Nat.all_eq_finRange_all, Fin.forall_iff]
theorem tb_shift (N i b) : tb (N >>> i) b = tb N (i + b) := by rw [tb, Nat.testBit_shiftRight]; rfl
namespace Tables
variable (T : Tables) (x : Stmt) (po : ℕ) (w : Fin T.nw → Fin 64 → F2[X])
/-- Entry n of the row of a cell. -/
noncomputable def bit (c : Cel) (n : ℕ) : F2 := (entIx n).elim 0 fun i => ∑ j, ∑ b, if T.cel j b = some c then cf F2 i (w j b) else 0
noncomputable def nu (h a : ℕ) : Row → ℕ → F2
  | .one, _ => 1
  | .pub, n => tb (val x.pubs) n
  | .port, n => tb po n
  | .cell h a i s y, n => if !y || x.p = 1 then T.bit w (a, i, 4 * h + s) n else 0
  | .loc i s q, n => view kp (T.bit w (a, i, 4 * h + s)) (rcw s) n q
variable {T x po w} {k : T.Ok}
theorem ent_row (c) : (fun n => (grid x po k).ent n ((grid x po k).row w c)) = fun n => φ (T.bit w c n) := _root_.funext fun n => by
  show (entIx n).elim 0 (cf F) _ = _
  unfold bit; cases entIx n with
  | none => exact (map_zero _).symm
  | some i =>
    simp only [Option.elim, Grid.row, comb, map_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    show cf F i (C (if T.cel j b = some c then 1 else 0) * _) = _
    split <;> simp [cf_map]
theorem rcw_eq (h s) : (rcw (4 * h + s) : ℕ → F) = fun n => φ (rcw s n) := _root_.funext fun n => by
  rw [rcw, rcw, show (4 * h + s) % 4 = s % 4 by omega]; split <;> simp
variable (W : (inner x po k).Wit w)
include W
theorem cross (h a) {e b} (he : e < T.ne) (hb : b < 128) : ev (T.nu x po w h a) (T.xat T.E[e]! b) = 0 := by
  have := CharTwo.add_eq_zero.mpr (W (.inr ⟨e, he⟩))
  refine B1_zero (β := fun b => ev (T.nu x po w h a) (T.xat T.E[e]! b)) (Eq.trans ?_ this) hb
  simp only [xat, ev_app, ev_flat, ev_kat (ν := T.nu x po w h a) rfl]
  refine (map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ (img_B1 _).symm)))))
  · show _ = (List.map _ (T.tmX x e)).sum
    rw [B1_list, tmX, List.map_map, filter_sum]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    simp only [Function.comp_def, ent_row, patX_eq, ev, List.map_map, TE.row, nu]
    split
    · rfl
    · simp only [List.map_const', List.sum_replicate, smul_zero]; exact map_zero B1
  all_goals
    simp only [ev, List.map_map, Function.comp_def, nu, img_B1, ← tb_shift]
    exact B1_list _ _
theorem local' {h a t p n} (hh : h < T.be) (ha : a < 64) (ht : t < 32) (hp : p < 16) (hn : n < 512) (fl : (T.lc (T.c h a) t p).T.all (·.flat) = true) :
    ev (T.nu x po w h a) (T.lat (T.lc (T.c h a) t p) n) = ((T.P[64 * h + a]!.filter fun z : TP => z.to = t ∧ z.pl = p).map fun z =>
      ∑ i ∈ range T.TN, tb (T.tw x z.f i) n * T.bit w (a, z.i, 4 * h + z.s) (64 + i)).sum := by
  have hv : n / 16 % 4 < 4 := by omega
  have := CharTwo.add_eq_zero.mpr (W (.inl (⟨h, hh⟩, ⟨a, ha⟩, ⟨t, ht⟩, ⟨p, hp⟩, ⟨_, hv⟩)))
  rw [show n = at8 (n / 16 % 4) (8 * (n % 16) + n / 64) by
    rw [at8, show (8 * (n % 16) + n / 64) % 8 = n / 64 by omega, show (8 * (n % 16) + n / 64) / 8 = n % 16 by omega]; omega]
  generalize n / 16 % 4 = v at hv this
  refine CharTwo.add_eq_zero.mp (B1_zero (β := fun b => ev (T.nu x po w h a) (T.lat (T.lc (T.c h a) t p) (at8 v b)) +
    ((T.P[64 * h + a]!.filter fun z : TP => z.to = t ∧ z.pl = p).map fun z =>
      ∑ i ∈ range T.TN, tb (T.tw x z.f i) (at8 v b) * T.bit w (a, z.i, 4 * h + z.s) (64 + i)).sum) (Eq.trans ?_ this) (by omega))
  show _ = (List.map _ (T.tmL x h a t p v)).sum + gd v (T.lc (T.c h a) t p).C
  simp only [lat, ev_app, ev_flat, ev_kat (ν := T.nu x po w h a) rfl, tmL, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    add_assoc, ent_row]
  refine (map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans ((add_comm _ _).trans
    (congrArg₂ _ ?_ (gd_eq _ _).symm)))))) <;> refine (B1_list _ _).trans (congrArg List.sum (List.map_congr_left fun z m => ?_))
  · show _ = _ * Sym kp ze _ (rcw _) _ _
    rw [rcw_eq, sym_eq (List.all_eq_true.mp fl z m) hv]
    refine congrArg B1 (_root_.funext fun b => ?_)
    simp only [TT.at, pl]; split
    · cases plane z.y (at8 v b / 64 - z.sh) <;> simp [ev, nu]
    · rfl
  · rw [patL_eq]; simp only [ev, List.map_map, Function.comp_def, nu, view]
  · have := congrFun (ent_row (x := x) (po := po) (k := k) (w := w) (a, z.i, 4 * h + z.s))
    simp only [this, gd_eq, B1_sum]
theorem xhas_ok (h a) {m f} (e : T.xhas m f = true) : Holds (T.nu x po w h a) f := fun j l => by
  simp only [xhas, nat_all, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨z, -, -, ⟨a, b⟩, c⟩ := e j l
  rw [← ev_at rfl, ← c]; exact cross W _ _ a b
theorem lhas_ok {h a f} (hh : h < T.be) (ha : a < 64) (e : T.lhas (T.c h a) f = true) {j} (l : j < f.2.1) :
    (f.2.2.map (·.ev (T.nu x po w h a) j)).sum = ((T.P[64 * h + a]!.filter fun z : TP => z.to = f.1.1 ∧ z.pl = f.1.2.1).map fun z =>
      ∑ i ∈ range T.TN, tb (T.tw x z.f i) (f.1.2.2 + j) * T.bit w (a, z.i, 4 * h + z.s) (64 + i)).sum := by
  simp only [lhas, nat_all, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := e
  rw [← ev_at rfl, ← e j l]; exact local' W hh ha a b (by omega) d
end Tables
end ByteValidator
