import CommitFirst.PullbackTranspose
/-! The transposition identity of the protocol's front on the dump, on numbers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Finset
variable {E : Type} [CommRing E] (b : ByteArray) (B : DB) (Cn : ℕ) (lk : ℕ → ℕ × ℕ) (cel : ℕ → K) (th η : E)
/-- the variables: one, bits read off their cells, cells -/
def vOf (j : ℕ) : K := if j = 1024 * Cn then 1#64 else if Cn < j / 1024 then bitK ((cel (lk j).1).getLsbD ((lk j).2 % 60)) else cel j
def ev (t : T) : E := io th t.c0 + η * io th t.c1 + η * η * io th t.c2
/-- operand k of position p in instance I -/
def tab (v : ℕ → K) (k I p : ℕ) : E := if p < 12224 then tE (frm b B.d (WF B Cn v I) k p) else
  if p - 12224 < (if k < 2 then 38 else 64) then ev th η (lcv v (G B.d k (p - 12224) I)) else 0
/-- the clauses of wfF that the front uses -/
structure Wf : Prop where
  kb : B.d.kb = 0
  rf : ∀ x ∈ B.d.RF, (1024 * (x >>> 24 % 65536) + x >>> 40) / 1024 < Cn ∧
    (x / 65536 % 256 < 63 ∨ 128 ≤ x / 65536 % 256 ∧ x / 65536 % 256 < 247)
  cn : ∀ x ∈ B.d.CN, x.1 / 65536 < 63 ∨ 128 ≤ x.1 / 65536 ∧ x.1 / 65536 < 247
  bt : ∀ q ∈ B.BT, Cn < q[3]! / 1024 ∧ q[4]! / 1024 < Cn ∧ q[5]! < 60
  rb : ∀ x ∈ B.RB, x[1]! < 63 ∧ Cn < x[3]! / 1024
  lo : ∀ q ∈ B.d.rows, ∀ x ∈ q.e, 1024 * x.1 + x.2.1 < 2 ^ 30 ∧ (q.kind = 3 → x.2.2.2.drop 1 = [0, 0])
lemma wf_of {r0} (h : wfF B Cn r0 = true) : Wf B Cn := by
  simp only [wfF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, -⟩, h4⟩, -⟩, h5⟩, -⟩, h6⟩ := h
  refine ⟨h1.2.2.1, fun x m => ⟨(h2 x m).1.1, (h2 x m).2.2.1⟩, fun x m => (h3 x m).1, fun x m => ⟨(h4 x m).1, (h4 x m).2.2.1.1, (h4 x m).2.2.2⟩,
    fun x m => ⟨(h5 x m).2.2.2.2.1, ?_⟩, fun q m x n => ⟨?_, fun k => ?_⟩⟩
  · obtain ⟨q, a, e⟩ := (h5 x m).2.2.2.2.2.2
    exact e ▸ (h4 q a).1
  · rcases ((h6 q m).2 x n).2.2 with c | c | ⟨q, a, e⟩
    · omega
    · omega
    · have := (h4 q a).2.1; omega
  · have := (h6 q m).1.2.2
    rw [if_neg (by omega)] at this
    exact this.2.2.2 x n
lemma io_dot (x : K) : io th x = dotB (th ^ ·) x := by rw [dotB, lsum]; rfl
variable {B Cn} (w : Wf B Cn)
include w
lemma atF0 (k s I) (q : GR) : atF B.d.kb k s I q = if q.kind = k ∧ q.slot = s ∧ I = q.I then q.e.map fun x => (1024 * x.1 + x.2.1,
    ⟨.ofNat 64 (x.2.2.2.getD 0 0), .ofNat 64 (x.2.2.2.getD 1 0), .ofNat 64 (x.2.2.2.getD 2 0)⟩) else [] := by
  simp only [atF, w.kb, pow_zero, Nat.div_one, ite_self, mul_one, Nat.mod_one, add_zero]
variable (h2 : (2 : E) = 0) (hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1)
include h2
omit w in
lemma ev_add (s t) : ev th η (fadd s t) = ev th η s + ev th η t := by simp only [ev, fadd, io_xor _ h2]; ring
include hth
omit w in
lemma ev_lcv {α : Type} (v : ℕ → K) (f : α → ℕ × T) : ∀ l : List α,
    ev th η (lcv v (l.map f)) = (l.map fun x => ev th η (f x).2 * io th (v (f x).1)).sum
  | [] => by simp [ev, T.zero, io_zero]
  | x :: l => by
    rw [List.map_cons, lcv, ev_add th η h2, ev_lcv v f l, List.map_cons, List.sum_cons]
    simp [ev, fmul, io_mul _ h2 hth, add_mul, mul_assoc]
variable (eq wf : ℕ → E) {n : ℕ} (he : ∀ I, n ≤ I → eq I = 0) (hf : ∀ i, 4 ≤ i → wf i = 0)
include he
lemma glue_k (v : ℕ → K) (k m) (c : ℕ → E) (hc : ∀ s, m ≤ s → c s = 0) : ∑ I ∈ range n, ∑ s ∈ range m, eq I * c s * ev th η (lcv v (G B.d k s I)) =
    (B.d.rows.map fun q => if q.kind = k then (q.e.map fun x => eq q.I * c q.slot * (io th (.ofNat 64 (x.2.2.2.getD 0 0)) +
      η * io th (.ofNat 64 (x.2.2.2.getD 1 0)) + η * η * io th (.ofNat 64 (x.2.2.2.getD 2 0))) * io th (v (1024 * x.1 + x.2.1))).sum else 0).sum := by
  have z : ev th η T.zero = 0 := by simp [ev, T.zero, io_zero]
  refine sum_key v (fun I s t => eq I * c s * ev th η t) (fun _ _ => by rw [z, mul_zero]) (fun _ _ _ _ => by
    rw [ev_add th η h2, mul_add]) n m (fun I s => atF B.d.kb k s I) _ _ fun q _ => ?_
  simp only [atF0 w]
  split_ifs with a
  · rw [sum_eq_single q.I (fun I _ r => sum_eq_zero fun s _ => by rw [if_neg (by simp [r]), lcv, z, mul_zero])
      fun r => by simp [he _ (by simpa using r)], sum_eq_single q.slot (fun s _ r => by rw [if_neg (by simp [r.symm]), lcv, z, mul_zero])
      fun r => by simp [hc _ (by simpa using r)], if_pos ⟨a, rfl, rfl⟩, ev_lcv th η h2 hth, ← List.sum_map_mul_left]
    simp only [mul_assoc, ev]
  · exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by rw [if_neg (by simp [a]), lcv, z, mul_zero]
include hf
theorem transp (hg : ∀ p < 12224, ∀ k < 4, dg b B.d 0 k p ≤ 21248 + nN b B) (wa wb wc : ℕ → E) :
    let v := vOf Cn lk cel; let W := wN b B (pullA b B wa wb wc) (th ^ ·); let G' := Ge B (io th) η eq wf (csN wa wb wc) W
    ∑ I ∈ range n, eq I * ∑ p ∈ range 12288, (wa p * tab b B Cn th η v 0 I p + wb p * tab b B Cn th η v 1 I p +
      wc p * tab b B Cn th η v 2 I p) + ∑ i ∈ range 4, wf i * io th (lcv v (G B.d 3 i 0)).c0 =
    (B.d.CN.map fun x => eq (x.1 % 65536) * dotB (W (x.1 / 65536)) (.ofNat 64 x.2)).sum +
      ((Te B Cn lk eq G').map fun e => e.2.2 * dotB (W e.1) (cel e.2.1)).sum + gOne Cn G' := by
  intro v W G'
  have res : ∀ L : List (ℕ × E), ((L.map fun e => if e.1 = 1024 * Cn then (0, 0, 0) else if Cn < e.1 / 1024 then
      (68 + (lk e.1).2 % 60, (lk e.1).1, e.2) else (63, e)).map fun e : ℕ × ℕ × E => e.2.2 * dotB (W e.1) (cel e.2.1)).sum + gOne Cn L =
      (L.map fun e => e.2 * io th (v e.1)).sum := fun L => by
    rw [gOne, List.map_map, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp only [v, vOf, Function.comp]
    split_ifs
    · simp [io_one]
    · rw [add_zero, dotB_eq, sum_eq_single_of_mem ((lk e.1).2 % 60) (mem_range.2 (by omega)) fun z _ r => by
        simp only [W, wN]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]]
      simp only [W, wN]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, trivial⟩]
      cases (cel _).getLsbD _ <;> simp [tE, bitK, io_one, io_zero]
    · rw [add_zero, io_dot]; rfl
  rw [Te, List.map_append, List.sum_append, add_assoc, add_right_comm, res]
  simp only [G', Ge, List.map_append, List.sum_append, List.map_map]
  have d : ∀ I, ∑ p ∈ range 12288, (wa p * tab b B Cn th η v 0 I p + wb p * tab b B Cn th η v 1 I p + wc p * tab b B Cn th η v 2 I p) =
      ∑ u ∈ range 256, dw W u (WF B Cn v I u) + ∑ k ∈ range 3, ∑ s ∈ range 64,
        (if s < (if k < 2 then 38 else 64) then csN wa wb wc k s else 0) * ev th η (lcv v (G B.d k s I)) := fun I => by
    rw [show 12288 = 12224 + 64 from rfl, sum_range_add, ← pull_ok b B h2 _ hg, sum_comm]
    refine congrArg₂ _ (sum_congr rfl fun p m => ?_) (sum_congr rfl fun s m => ?_)
    · simp only [tab, if_pos (mem_range.1 m)]
    · simp [tab, sum_range_succ, csN]
  have c0 : ∀ u p q, dw W u (lcv v (p ++ q)).c0 = dw W u (lcv v p).c0 + dw W u (lcv v q).c0 := fun u p q => by
    rw [lcv_append]; unfold dw; split_ifs; exacts [dotB_xor h2 _ _ _, by simp]
  simp only [d, mul_add, sum_add_distrib, mul_sum, WF, WB, Wl, c0, ← mul_assoc]
  rw [sum_filt h2 v eq W he (· % 65536) (· / 65536 % 256), sum_filt (α := ℕ × ℕ) h2 v eq W he (·.1 % 65536) (·.1 / 65536),
    sum_filt (α := List ℕ) h2 v eq W he (·[0]!) (·[1]!), sum_comm, sum_congr rfl fun k _ => glue_k th η w h2 hth eq he v k 64 _ fun s a =>
      if_neg (by split <;> omega)]
  have f := glue_k th 0 w h2 hth (fun I => if I = 0 then 1 else 0) (n := 1) (fun I a => if_neg (by omega)) v 3 4 wf hf
  simp only [sum_range_one, if_true, one_mul, ev, zero_mul, add_zero] at f
  have r : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 : E, a1 = b4 → a2 = b1 → a3 = b3 → a4 + a5 = b2 → a1 + a2 + a3 + a4 + a5 = b1 + (b2 + b3 + b4) := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl; ring
  rw [f]
  refine r _ _ _ _ _ _ _ _ _ (congrArg _ (List.map_congr_left fun x m => ?_)) (congrArg _ (List.map_congr_left fun x m => ?_))
    (congrArg _ (List.map_congr_left fun x m => ?_)) ?_
  · have := w.rf x m
    simp only [Function.comp, v, vOf, dw, one, kT, one_kmul]
    rw [if_pos this.2, if_neg (by omega), if_neg (by omega)]
  · simp only [v, vOf, dw, kT, if_true, kmul_one]
    rw [if_pos (w.cn x m)]
  · have := w.rb x m
    simp only [Function.comp, v, vOf, dw, kT]
    rw [if_pos (.inl this.1), if_neg (by omega), if_pos this.2]
    cases (cel _).getLsbD _ <;> simp [bitK, io_one, io_zero, dotB_zero]
  · simp only [sum_range_succ, sum_range_zero, zero_add, ← List.sum_map_add]
    generalize B.d.rows = l
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih, List.map_cons, List.sum_cons]
      congr 1
      obtain ⟨k, s, _, I, e⟩ := q
      dsimp only
      match k with
      | 0 | 1 | 2 => simp [Function.comp_def, mul_add, mul_assoc]
      | 3 => by_cases a : I = 0 <;> simp [Function.comp_def, a]
      | k + 4 => simp [Function.comp_def, show ¬ k + 4 < 3 by omega]
end CommitFirst
#print axioms CommitFirst.transp
