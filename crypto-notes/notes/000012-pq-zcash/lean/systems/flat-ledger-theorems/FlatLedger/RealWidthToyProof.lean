import FlatLedger.ToyInstances
import FlatLedger.RealWidthFormats
/-! Non-vacuity at real widths: ledger, formats, depths and encoding are the real ones; H is a function on bit strings
that shows tag, number and first bits; the proof system is a toy one. A cheater mints a note in range. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.ToyWidths
open Par Gate Gate.OneCallLayout
irreducible_def H0 (s : List Gate.F) : Bv 512 := res 512 (cat 1 0 (cat 56 (lane (s.drop (s.length - 64))) (lane s)))
theorem shown : ∀ x ι t, ∀ i < 56, ex (H0 (x ++ tail ι t)) (i + 1) = cat 51 (bits ι) (cat 5 (bits t) (bits 0x9F)) i := by
    intro x ι t i hi
    rw [H0_def, ex_res (by omega), List.length_append, tail, str_len, Nat.add_sub_cancel, List.drop_left, cat, if_neg (by omega),
      cat, Nat.add_sub_cancel, if_pos hi, lane_str, if_pos (by omega)]
theorem sig {x x' ι ι' t t'} (e : ∀ i < 56, ex (H0 (x ++ tail ι t)) (i + 1) = ex (H0 (x' ++ tail ι' t')) (i + 1)) :
    ι % 2 ^ 51 = ι' % 2 ^ 51 ∧ t % 2 ^ 5 = t' % 2 ^ 5 := by
  have k := shown
  have : Ag 56 _ _ := fun i hi => (k x ι t i hi).symm.trans ((e i hi).trans (k x' ι' t' i hi))
  rw [ag_cat (by omega), ag_cat (by omega), ag_bits, ag_bits] at this
  exact ⟨this.1, this.2.1⟩
theorem deep (s) {i} (hi : i < 198) : ex (H0 s) (56 + i + 1) = lane s i := by
  rw [H0_def, ex_res (by omega), cat, if_neg (by omega), cat, if_neg (by omega)]; congr 1; omega
def Z : Side := ⟨0, H0, Slh.const word128 0, Unit, Unit, Unit, Unit, fun _ _ _ => [], fun _ _ => none, id, 8, 0, by norm_num,
  fun _ => [1], fun _ => by simp, fun _ _ _ => some 512, fun _ _ => true⟩
noncomputable abbrev P := par Z
theorem of_bits {x y : Bv 512} (e : P.bits x = P.bits y) : ∀ i < 254, ex x (i + 1) = ex y (i + 1) := (bits_iff Z x y).mp e
theorem tags {c c' : Cl} (e : ∀ i < 56, ex (P.h c) (i + 1) = ex (P.h c') (i + 1)) : tag c % 2 ^ 5 = tag c' % 2 ^ 5 := by
  obtain ⟨x, ι, a⟩ := enc_tail 0 c
  obtain ⟨x', ι', a'⟩ := enc_tail 0 c'
  change ∀ i < 56, ex (H0 (enc 0 c)) (i + 1) = ex (H0 (enc 0 c')) (i + 1) at e
  rw [a, a'] at e; exact (sig e).2

noncomputable def o : P.Opening := ⟨P.kd 0 0, 0, 0, 0, 5, 0, 0⟩
noncomputable def y (i : ℕ) : Bv 512 := P.h (.dm 0 i)
noncomputable def q : P.Ports := ⟨y, fun _ => y 2, y 3, 0, 0, 0⟩
noncomputable def f : P.Form := ⟨⟨2, -1, [], [0], [[]], 0, P.name (y 3)⟩, 0, 1, o.cm, fun i => P.name (y i), fun _ => 0⟩
noncomputable def w : P.Wit := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, (100 + ·), fun _ => ⟨false, 0, 0, 0, 5, 0, 0, 0, 0, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩⟩
noncomputable def V : View P := ⟨1, [(⟨0, f⟩, q)], 0, fun _ => ⟨0, 0, 0, 0, fun _ => (), fun _ => (), 0⟩, [], [o]⟩
noncomputable def J : Job P := ⟨0, ⟨0, 0, [], 0, 0, 0, 0, fun _ => none, fun _ => .fill 0 []⟩, 0, 0, [], [], 0, 0, 0, 0, 0, 0, 0⟩
noncomputable def z : ℕ → Bv 512
  | 0 => 0
  | d+1 => P.h (.nd false (d + 1) (z d) (z d))
/-- The one listed call of each tag and number. -/
noncomputable def can : ℕ → ℕ → Cl
  | 1, _ => .vk 0 | 2, _ => .kd (P.h (.vk 0)) 0 | 3, _ => .ak 0 o.kd | 4, _ => .nk 0
  | 5, _ => .pk (P.h (.ak 0 o.kd)) (P.h (.nk 0)) | 6, _ => .ow 0 (P.pk o.kd 0 0)
  | 7, ι => if ι = 5 then .cm o.ow 0 0 5 else .cm 0 f.sd.a (ι - 100) ι
  | 10, ι => .nf o.kx o.cm ι | 11, ι => .dm 0 ι | 13, _ => .B 0 ((w.plan f.sd).D 2) 2
  | 14, ι => .D ((w.plan f.sd).D (ι - 1)) none ι
  | 15, ι => if ι = 0 then .fe0 0 0 0 0 else .fe1 (P.h (.fe0 0 0 0 0)) (some 1)
  | _, ι => .nd false ι (z (ι - 1)) (z (ι - 1))
def Can (c : Cl) : Prop := enc 0 c = str 1088 (inp 0 c) ∧ c = can (tag c % 2 ^ 5) (fld 0 c).2.2 ∧ (fld 0 c).2.2 < 2 ^ 51
theorem Can.eq {c c'} (a : Can c) (b : Can c') (e : ∀ i < 56, ex (P.h c) (i + 1) = ex (P.h c') (i + 1)) : c = c' := by
  have t := tags e
  change ∀ i < 56, ex (H0 (enc 0 c)) (i + 1) = ex (H0 (enc 0 c')) (i + 1) at e
  rw [a.1, b.1, inp, inp, str_blk, str_blk] at e
  have := (sig e).1
  rw [Nat.mod_eq_of_lt a.2.2, Nat.mod_eq_of_lt b.2.2] at this
  rw [a.2.1, b.2.1, t, this]
theorem Can.name {c c'} (a : Can c) (b : Can c') (e : P.name (P.h c) = P.name (P.h c')) : c = c' := a.eq b fun i hi => by
  have k : ∀ x : Bv 512, ex (P.h (.nm x)) (56 + (i + 1) + 1) = ex x (i + 1) := fun x =>
    (deep (str 1088 (blk (ex x) 0 0 12)) (by omega)).trans (by rw [lane_str, if_pos (by omega), blk, cat, if_pos (by omega)])
  exact (k _).symm.trans ((of_bits e _ (by omega)).trans (k _))
theorem cdm (i) (h : i < 2 ^ 51) : Can (.dm 0 i) := ⟨rfl, rfl, h⟩
theorem cnf (i) (h : i < 2 ^ 51) : Can (.nf o.kx o.cm i) := ⟨rfl, rfl, h⟩
theorem ctree (d) : ∀ p, d < 2 ^ 51 → P.tn false (fun _ => 0) d p = z d ∧ ∀ c ∈ P.tcalls false (fun _ => 0) d p, Can c := by
  induction d with
  | zero => exact fun _ _ => ⟨rfl, fun _ h => nomatch h⟩
  | succ d ih =>
    intro p h
    have a := ih (2 * p) (by omega)
    have b := ih (2 * p + 1) (by omega)
    rw [tn, tcalls, a.1, b.1]
    exact ⟨rfl, List.forall_mem_cons.mpr ⟨⟨rfl, rfl, h⟩, fun c hc => (List.mem_append.mp hc).elim (a.2 c) (b.2 c)⟩⟩
theorem ix0 : P.ix 0 = 0 := by decide
theorem pb0 : P.pb 0 = false := by decide
theorem pbf : P.pb f.l = false := (congrArg P.pb (rfl : f.l = 0)).trans pb0
theorem cop : ∀ c ∈ o.calls, Can c := by
  simp only [Opening.calls, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> exact ⟨rfl, rfl, by simp [fld, o]⟩
theorem cwide : ∀ c ∈ V.wide, Can c := by
  intro c hc
  have e : nleaf (pre (P := P) [⟨0, f⟩] 0) = fun _ => 0 := funext fun p => by simp [nleaf, Par.pre, notes]
  simp only [View.wide, View.ch, V, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.range_zero, vcalls, show f.l = 0 from rfl, ix0, e, Opening.wide, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with hc | hc | ⟨g, hg, rfl⟩
  exacts [(ctree _ _ (by norm_num)).2 c hc, cop c hc, cnf g (hg.trans (by norm_num))]
theorem cwit : ∀ c ∈ w.calls f, Can c := by
  intro c hc
  simp only [Wit.calls, Wit.inCalls, kcalls, Plan.calls, show f.l = 0 from rfl, ix0, List.range_zero, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | rfl) | (rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, (hc | rfl | rfl | rfl) | hc⟩
  iterate 5 exact ⟨rfl, rfl, by simp [fld, Wit.plan, f]⟩
  · exact ⟨rfl, rfl, by change i < 2 at hi; change i + 1 < _; omega⟩
  · exact cop c hc
  · exact cdm _ (by norm_num)
  · exact cdm _ (by norm_num)
  · change i < 2 at hi
    refine ⟨rfl, ?_, by change 100 + i < _; omega⟩
    interval_cases i <;> rfl
  · cases hc
theorem cshort : ∀ c ∈ V.short ++ J.short V, c = .tx f.sd ∨ ∃ d, Can d ∧ c = .nm (P.h d) := by
  intro c hc
  simp only [View.short, V, J, Job.short, dshort, dwide, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.range_zero, tieCalls, Opening.short, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | rfl) | ⟨i, hi, rfl | rfl⟩) | ⟨g, hg, rfl⟩
  exacts [.inl rfl, .inr ⟨_, cdm 3 (by norm_num), rfl⟩, .inr ⟨_, cdm i (lt_trans hi (by norm_num [f])), rfl⟩,
    .inr ⟨_, cdm 2 (by norm_num), rfl⟩, .inr ⟨_, cnf g (hg.trans (by norm_num)), rfl⟩]
theorem s1 : NoColl (fun c => P.bits (P.h c)) (V.short ++ J.short V) := by
  intro a ha b hb e
  have t := tags fun i hi => of_bits e i (by omega)
  rcases cshort a ha with rfl | ⟨c, x, rfl⟩ <;> rcases cshort b hb with rfl | ⟨d, y, rfl⟩
  · rfl
  · simp [tag] at t
  · simp [tag] at t
  · rw [x.name y e]
theorem nc {ws : List P.Wit} (h : ∀ x ∈ ws, x = w) : NC P (V.all ws ++ J.wide V) := by
  have k : ∀ c ∈ V.all ws ++ J.wide V, Can c := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact cwide c hc
      · obtain ⟨⟨x, u⟩, hx, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨a, b⟩ := List.of_mem_zip hx
        rw [h u b, List.mem_singleton.mp a] at hc
        exact cwit c hc
    · cases hc
  exact fun a ha b hb e => (k a ha).eq (k b hb) fun i hi => congrFun e ⟨i + 1, show i + 1 < 456 by omega⟩
theorem fmt : TxF 0 f.sd := ⟨by decide, by decide, lt_trans (name_lt (P := P) (y 3)) (fm Z).top, by decide, rfl, rfl, by simp [f], by decide⟩
theorem valid : Valid V.len V.ch := by
  refine ⟨List.pairwise_singleton _ _, fun x h => List.mem_singleton.mp h ▸ Nat.one_pos, fun x h => List.mem_singleton.mp h ▸
    ⟨le_rfl, by decide, by decide, by decide, by decide, rfl, fun _ _ _ => rfl, by decide, ⟨512, rfl, by decide⟩, ?_⟩, ?_, fun t => ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true fmt, rfl⟩
  · change [Mined.slot ⟨0, f⟩ 0, Mined.slot ⟨0, f⟩ 1].Pairwise _
    refine List.pairwise_pair.mpr ⟨fun c => ?_, fun c => by simpa [Mined.slot, pbf] using c.1⟩
    have := c.2
    rw [filed, if_pos (by exact c.1)] at this
    cases (cdm 0 (by norm_num)).name (cdm 1 (by norm_num)) this
  · cases t <;> simp [Par.load, View.ch, V, f]
theorem rng : o.Rng := ⟨by decide, by decide, by decide⟩
theorem sup : Sup V.ch [o] := by
  refine ⟨by simp, fun _ h => List.mem_singleton.mp h ▸ ⟨rng, 0, mem_notes.mpr ⟨_, List.mem_singleton_self _, by decide,
    List.mem_cons_self⟩, fun g _ hg hm => ?_⟩, by decide⟩
  obtain ⟨x, hx, i, hi, -, e⟩ := mem_F.mp hm
  obtain rfl := List.mem_singleton.mp hx
  rw [filed, if_pos (by exact (by decide : P.era 0 = P.ix 0))] at e
  cases (cdm i (lt_trans hi (by norm_num [f]))).name (cnf g (hg.trans (by norm_num))) e
end FlatLedger.ToyWidths
