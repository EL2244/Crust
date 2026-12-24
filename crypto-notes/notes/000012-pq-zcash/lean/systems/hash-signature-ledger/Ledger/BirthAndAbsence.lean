import Ledger.BreakTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace PrunedLedger
instance : Ok 2 .an .an := ⟨by decide⟩
instance : Ok 2 .nd .nd := ⟨by decide⟩
instance : Ok 2 .cm .cm := ⟨by decide⟩
instance : Ok 2 .nf .cm := ⟨by decide⟩
instance : Ok 2 .cm .nf := ⟨by decide⟩
instance : Zo 2 .nd := ⟨by decide⟩
instance : Zo 2 .cm := ⟨by decide⟩
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : InjR 2 H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
@[simp] theorem map_cast (l : List Nat) : l.map (Nat.cast : Nat → Nat) = l := by
  induction l <;> simp_all

theorem N1.c_pos (hP : P.Ok) {Y : Form} (h : N1 P Y) : 0 < Y.eff.c := by
  rw [h.2.2.2.1]; apply Nat.div_pos _ hP.C; have := h.1; omega
theorem N1.le_cC (hP : P.Ok) {Y : Form} (h : N1 P Y) : Y.pairs.length ≤ Y.eff.c * P.C := by
  rw [h.2.2.2.1, h.2.2.1]
  have := Nat.div_add_mod (Y.eff.n + P.C - 1) P.C
  have := Nat.mod_lt (Y.eff.n + P.C - 1) hP.C
  rw [Nat.mul_comm]; omega
theorem chunks_take {α} (l : List α) (m : Nat) :
    (List.range m).flatMap (chunk P l) = l.take (m * P.C) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]; simp [chunk]
theorem chunks_eq {α} {l : List α} {m : Nat} (h : l.length ≤ m * P.C) :
    (List.range m).flatMap (chunk P l) = l := by rw [chunks_take, List.take_of_length_le h]

def WForm.op (P : Params) (H : Hash Nat) (Y : WForm) (j : Nat) : Opening Nat :=
  (Y.v j).opening P H (if j = 0 then Y.eff.vb else 0) (j + 1 = Y.eff.c)
theorem Ring.cellPairs {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2.1
theorem Ring.pairs (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := by
  rw [← chunks_eq (h.1.le_cC hP)]
  exact List.flatMap_congr fun j hj => h.cellPairs (List.mem_range.1 hj)
theorem Ring.last (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.fee ≤ Y.last.cap ∧ Y.last.cap ≤ Y.last.w ∧
    Y.last.w ≤ P.M ∧ Y.cms = Y.change.cm H := by
  have hc := h.1.c_pos hP
  have := (h.2 (Y.eff.c - 1) (by omega)).2.2.2.2.1.2.2 (Y.fee, Y.cms)
    (by simp [Form.inst]; omega)
  exact this

theorem Cell.mem_outs {c : Cell Nat} {t} : t ∈ c.outs H ↔
    ∃ ak θ s, .out ak t.v θ t.κ s ∈ c.acts ∧ t.ψ = H .pad [c.ρ, s] := by
  simp only [Cell.outs, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
    cases a with
    | spend => simp [Act.isSpend] at hs
    | out ak v θ κ s => exact ⟨ak, θ, s, ha, rfl⟩
  · rintro ⟨ak, θ, s, ha, e⟩
    exact ⟨_, ⟨ha, rfl⟩, by cases t; simp_all [Act.tri]⟩
theorem Cell.mem_ins {c : Cell Nat} {N} : N ∈ c.ins ↔ ∃ θ, .spend N θ ∈ c.acts := by
  simp only [Cell.ins, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩; cases a <;> simp at e; exact ⟨_, e ▸ ha⟩
  · rintro ⟨θ, h⟩; exact ⟨_, h, rfl⟩

end
section
variable {P : Params} {H : Hash Nat} {h : List Nat → Nat}

theorem climb_append (x π π') : climb h x (π ++ π') = climb h (climb h x π) π' := by simp [climb]
theorem spell_concat (π : Path) (s) : spell (π ++ [s]) = spell π + 2 ^ π.length * s.1.toNat := by
  induction π with
  | nil => simp [spell]
  | cons a π ih => simp only [List.cons_append, spell, ih, List.length_cons]; ring
theorem spell_lt (π : Path) : spell π < 2 ^ π.length := by
  induction π with
  | nil => simp [spell]
  | cons a π ih => have := a.1.toNat_le; simp only [spell, List.length_cons, Nat.pow_succ]; omega
theorem climb_ne (hz : ∀ a, h a ≠ 0) {x} (hx : x ≠ 0) (π : Path) : climb h x π ≠ 0 := by
  induction π generalizing x with
  | nil => exact hx
  | cons s π ih => exact ih (hz _)
theorem tree_succ (d) {l : List Nat} (hl : l ≠ []) :
    tree h (d + 1) l = h [tree h d (l.take (2 ^ d)), tree h d (l.drop (2 ^ d))] := by
  cases l with | nil => exact absurd rfl hl | cons => rfl
theorem tree_nil (d) : tree h d [] = 0 := by cases d <;> rfl
theorem tree_climb (hi : ∀ a b, h a = h b → a = b) (hz : ∀ a, h a ≠ 0) {x} (hx : x ≠ 0) (π : Path) :
    ∀ l, climb h x π = tree h π.length l → l[spell π]? = some x := by
  induction π using List.reverseRecOn with
  | nil => intro l e; cases l <;> simp_all [climb, tree, spell]
  | append_singleton π s ih =>
    intro l e
    have hl : l ≠ [] := by rintro rfl; exact climb_ne hz hx _ (e.trans (tree_nil _))
    rw [climb_append, List.length_append, List.length_singleton, tree_succ _ hl] at e
    have e := hi _ _ e
    have lt := spell_lt π
    rw [spell_concat]
    obtain ⟨b, y⟩ := s
    cases b <;> simp [side] at e ⊢
    · have := ih _ e.1; rw [List.getElem?_take] at this; simpa [lt] using this
    · have := ih _ e.2; rw [List.getElem?_drop] at this; rw [Nat.add_comm]; exact this
theorem forest_climb (hP : 1 ≤ P.d) (hi : ∀ a b, h a = h b → a = b) (hz : ∀ a, h a ≠ 0) {x π ls}
    (hx : x ≠ 0) (c : Climbs P h x π (forest P h ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] := by
  obtain ⟨c1, c2⟩ := c
  rw [← List.take_append_drop P.d π, climb_append] at c2
  have a := tree_climb hi hz (climb_ne hz hx (π.take P.d)) (π.drop P.d) (ls.map (tree h P.d))
    (by rw [c2, List.length_drop, c1, Nat.add_sub_cancel_left]; rfl)
  rw [List.getElem?_map, Option.map_eq_some_iff] at a
  obtain ⟨l, a, b⟩ := a
  have := tree_climb hi hz hx (π.take P.d) l (by rw [← b]; congr 1; simp; omega)
  refine ⟨(List.getElem?_eq_some_iff.1 a).1, ?_⟩
  unfold index; rw [List.getD, a]; exact List.mem_of_getElem? this
theorem path_in_forest (hP : P.Ok) (hH : InjR 2 H) (t : Tag) [Ok 2 t t] [Zo 2 t] {x π ls} (hx : x ≠ 0)
    (c : Climbs P (H t) x π (forest P (H t) ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] :=
  forest_climb hP.d (fun _ _ e => (hH.eq.1 e).2) (fun _ => hH.ne) hx c

/-! gaps -/
theorem mem_ins {x y l} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons z l ih => unfold ins; split; simp; split <;> simp_all; tauto
theorem ins_sorted {x l} (hl : l.Pairwise (· < ·)) : (ins x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [ins]
  | cons z l ih =>
    have ⟨a, b⟩ := List.pairwise_cons.1 hl
    unfold ins; split
    · rename_i c; refine List.pairwise_cons.2 ⟨?_, hl⟩
      intro w hw; rcases List.mem_cons.1 hw with rfl | hw; exact c; exact c.trans (a w hw)
    split
    · exact hl
    · refine List.pairwise_cons.2 ⟨?_, ih b⟩
      intro w hw; rcases mem_ins.1 hw with rfl | hw; omega; exact a w hw
theorem mem_sort {y} {s : List Nat} : y ∈ s.foldr ins [] ↔ y ∈ s := by
  induction s <;> simp_all [mem_ins]
theorem sort_sorted (s : List Nat) : (s.foldr ins []).Pairwise (· < ·) := by
  induction s with | nil => simp | cons _ _ ih => exact ins_sorted ih
theorem zip_gap {q lo hi : Nat} : ∀ (l : List Nat) (a : Nat), (a :: l).Pairwise (· < ·) →
    (lo, hi) ∈ (a :: l).zip (l ++ [0]) → lo < q → (q < hi ∨ hi = 0) → a ≤ lo ∧ q ∉ l
  | [], a, _, m, _, _ => by simp at m; simp [m.1]
  | b :: l, a, s, m, h1, h2 => by
    have ⟨s1, s2⟩ := List.pairwise_cons.1 s
    have ab := s1 b (by simp)
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl⟩ | m
    · refine ⟨le_rfl, fun m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · have := (List.pairwise_cons.1 s2).1 q m; omega
    · have := zip_gap l b s2 m h1 h2
      refine ⟨by omega, fun m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact this.2 m
theorem gap_absent {s : List Nat} {q lo hi} (hz : 0 ∉ s) (m : (lo, hi) ∈ gaps s) (h1 : lo < q)
    (h2 : q < hi ∨ hi = 0) : q ∉ s := fun hq =>
  (zip_gap _ 0 (List.pairwise_cons.2 ⟨fun a ha => Nat.pos_of_ne_zero fun e => hz (e ▸ mem_sort.1 ha),
    sort_sorted s⟩) m h1 h2).2 (mem_sort.2 hq)
/-! forms -/
theorem mem_forms {α} {ch : List (List α)} {x} : x ∈ forms ch ↔ ∃ b, ch[x.1]? = some b ∧ x.2 ∈ b := by
  simp only [forms, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨b, hb, Y, hY, rfl⟩; exact ⟨_, hb, hY⟩
  · rintro ⟨b, hb, hY⟩; exact ⟨(b, x.1), hb, _, hY, rfl⟩
theorem forms_lt {α} {ch : List (List α)} {x} (m : x ∈ forms ch) : x.1 < ch.length := by
  obtain ⟨b, hb, _⟩ := mem_forms.1 m; exact (List.getElem?_eq_some_iff.1 hb).1
theorem forms_concat {α} (ch : List (List α)) (b) :
    forms (ch ++ [b]) = forms ch ++ b.map fun Y => (ch.length, Y) := by
  simp [forms, List.zipIdx_append]
theorem forms_pub (ch : WChain) : forms ch.pub = (forms ch).map fun x => (x.1, x.2.toForm) := by
  induction ch using List.reverseRecOn with
  | nil => rfl
  | append_singleton ch b ih =>
    simp only [WChain.pub, List.map_append, List.map_cons, List.map_nil, forms_concat] at ih ⊢
    rw [ih]; simp [Function.comp_def]
theorem mem_forms_take {α} {ch : List (List α)} {x ℓ} :
    x ∈ forms (ch.take ℓ) ↔ x ∈ forms ch ∧ x.1 < ℓ := by
  simp only [mem_forms, List.getElem?_take]; split <;> simp_all
@[simp] theorem pub_len (ch : WChain) : ch.pub.length = ch.length := by simp [WChain.pub]
theorem mem_shown {ch : Chain} {a} :
    a ∈ shown P ch ↔ ∃ x ∈ forms ch, ∃ p ∈ x.2.pairs, a = ⟨x.1 / P.E, x.2.e, p⟩ := by
  simp only [shown, List.mem_flatMap, List.mem_map, eq_comm]
theorem mem_F {ch : Chain} {f q} : q ∈ F P ch f ↔ ∃ a ∈ shown P ch, a.filed = (f, q) := by
  simp only [F, List.mem_map, List.mem_filter, decide_eq_true_eq, Shown.filed, Prod.mk.injEq, and_assoc]
theorem ep_mul_le (ℓ) : ep P ℓ * P.E ≤ ℓ := (Nat.div_mul_le_self ..).trans (by omega)
theorem F_final (hP : P.Ok) {ch : Chain} {ℓ f q} (hf : f < ep P ℓ) : q ∈ F P (ch.take ℓ) f ↔ q ∈ F P ch f := by
  simp only [mem_F, mem_shown, mem_forms_take]
  constructor
  · rintro ⟨a, ⟨x, ⟨hx, _⟩, r⟩, e⟩; exact ⟨a, ⟨x, hx, r⟩, e⟩
  · rintro ⟨a, ⟨x, hx, p, hp, rfl⟩, e⟩
    refine ⟨_, ⟨x, ⟨hx, ?_⟩, p, hp, rfl⟩, e⟩
    have e : x.1 / P.E = f := congrArg Prod.fst e
    have := (Nat.div_lt_iff_lt_mul (k := P.E) (by have := hP.L; omega)).1 (e ▸ hf)
    exact this.trans_le (ep_mul_le ℓ)
end
section
variable {P : Params} {H : Hash Nat}

def PairsOk (H : Hash Nat) (Y : WForm) : Prop := Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e)
structure Base (P : Params) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, N2 P x.1 x.2.toForm
  n4 : N4 P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, V1 H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j) ∧
    V7 P H (x.2.v j) ∧ V8 P H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j)

theorem mem_pub {ch : WChain} {x} (hx : x ∈ forms ch) : (x.1, x.2.toForm) ∈ forms ch.pub := by
  rw [forms_pub]; exact List.mem_map.2 ⟨x, hx, rfl⟩
theorem WitV.ring {ch : WChain} (h : WitV P H ch) {x} (hx : x ∈ forms ch) :
    Ring P H (anchor P H (ch.pub.take x.2.ℓ)) x.2 := ⟨(h.1.2.2.1 _ (mem_pub hx)).1, h.2 x hx⟩
theorem WitV.base (hP : P.Ok) (hH : InjR 2 H) {ch : WChain} (h : WitV P H ch) : Base P H ch where
  n2 _ hx := (h.1.2.2.1 _ (mem_pub hx)).2.1
  n4 := h.1.2.2.2
  pairs _ hx := (h.ring hx).pairs hP
  cms _ hx := ((h.ring hx).last hP).2.2.2
  v x hx j hj := have v := h.2 x hx j hj; ⟨v.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩

theorem mem_Yins {Y : WForm} {N} : N ∈ Y.ins ↔ ∃ j < Y.eff.c, N ∈ (Y.v j).ins := by simp [WForm.ins]
theorem mem_Youts {Y : WForm} {t} : t ∈ Y.outs H ↔ ∃ j < Y.eff.c, t ∈ (Y.v j).outs H := by
  simp [WForm.outs]
theorem PairsOk.mem {Y : WForm} (h : PairsOk H Y) {p} : p ∈ Y.pairs ↔
    (∃ N ∈ Y.ins, p = (N.nf H Y.e, N.nf H (Y.e + 1))) ∨ ∃ t ∈ Y.outs H, p = (t.cm H, t.ψ) := by
  rw [h]; simp only [List.mem_flatMap, List.mem_range, List.mem_map, mem_Yins, mem_Youts]
  constructor
  · rintro ⟨j, hj, a, ha, rfl⟩
    cases a with
    | spend N θ => exact .inl ⟨N, ⟨j, hj, Cell.mem_ins.2 ⟨θ, ha⟩⟩, rfl⟩
    | out ak v θ κ s => exact .inr ⟨_, ⟨j, hj, Cell.mem_outs.2 ⟨ak, θ, s, ha, rfl⟩⟩, rfl⟩
  · rintro (⟨N, ⟨j, hj, m⟩, rfl⟩ | ⟨t, ⟨j, hj, m⟩, rfl⟩)
    · obtain ⟨θ, m⟩ := Cell.mem_ins.1 m; exact ⟨j, hj, _, m, rfl⟩
    · obtain ⟨ak, θ, s, m, e⟩ := Cell.mem_outs.1 m
      refine ⟨j, hj, _, m, ?_⟩; cases t; simp_all [Act.pair, Act.tri]
theorem nf_ne_cm (hH : InjR 2 H) {N : Full Nat} {f} {t : Tri Nat} : N.nf H f ≠ t.cm H := by
  simp [Full.nf, Tri.cm, hH.eq]
theorem Base.leaf (hH : InjR 2 H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
    ((∃ p ∈ x.2.pairs, p.1 = t.cm H) ∨ t.cm H = x.2.cms) ↔ t ∈ x.2.makes H := by
  rw [B.cms x hx, Tri.cm_inj hH, WForm.makes, List.mem_append, List.mem_singleton]
  refine or_congr_left ⟨?_, fun m => ⟨_, (B.pairs x hx).mem.2 (.inr ⟨t, m, rfl⟩), rfl⟩⟩
  rintro ⟨p, hp, e⟩
  rcases (B.pairs x hx).mem.1 hp with ⟨N, _, rfl⟩ | ⟨t', m, rfl⟩
  · exact absurd e (nf_ne_cm hH)
  · exact (Tri.cm_inj hH).1 e ▸ m

theorem Base.birth_order_base (hP : P.Ok) (hH : InjR 2 H) {ch} (B : Base P H ch) {ℓ x w} (hl : ℓ ≤ ch.length)
    (ha : x.an = anchor P H (ch.pub.take ℓ)) (v1 : V1 H x w) (v7 : V7 P H w) (v8 : V8 P H x w) :
    x.e = ep P ℓ ∧ ∀ s ∈ w.spends,
    index P s.2.π < ℓ ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H := by
  have len : (ch.pub.take ℓ).length = ℓ := by simp [hl]
  have e := v1.symm.trans ha
  simp only [anchor, hH.eq, true_and, List.cons.injEq, and_true, len] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e1, fun s hs => ?_⟩
  · have c := v7.2 s hs
    rw [e2] at c
    obtain ⟨a, b⟩ := path_in_forest hP hH .nd (hH.ne) c
    rw [List.length_map, len] at a
    refine ⟨a, ?_⟩
    have a' : index P s.2.π < ch.length := by omega
    simp only [List.getD, List.getElem?_map, List.getElem?_take, a, if_true, WChain.pub,
      List.getElem?_eq_getElem a', Option.map_some, Option.getD_some, leaves, List.mem_flatMap,
      List.mem_map, List.mem_append, List.mem_singleton] at b
    obtain ⟨_, ⟨Y, hY, rfl⟩, b⟩ := b
    have m : (index P s.2.π, Y) ∈ forms ch := mem_forms.2 ⟨_, List.getElem?_eq_getElem a', hY⟩
    exact ⟨Y, m, (B.leaf hH m).1 b⟩

theorem spends_fst {Y : WForm} (h : ∀ j < Y.eff.c, V7 P H (Y.v j)) : Y.spends.map (·.1) = Y.ins := by
  unfold WForm.spends WForm.ins; rw [List.map_flatMap]
  exact List.flatMap_congr fun j hj => List.map_fst_zip (h j (List.mem_range.1 hj)).1.ge
def sp (ch : WChain) : List ((Nat × WForm) × Full Nat × Evid) :=
  (forms ch).flatMap fun x => x.2.spends.map fun s => (x, s)
end
theorem earlier {P : Params} {H : Hash Nat} (hP : P.Ok) (hH : InjR 2 H) {ch} (W : WitV P H ch) :
    ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  intro x hx N m
  have B := W.base hP hH
  rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨a, b, c⟩ := B.v x hx j hj
  have n := (B.n2 x hx).1
  obtain ⟨l, Y, m, t⟩ := (B.birth_order_base hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
  exact ⟨_, m, l.trans_le n, t⟩
end PrunedLedger
