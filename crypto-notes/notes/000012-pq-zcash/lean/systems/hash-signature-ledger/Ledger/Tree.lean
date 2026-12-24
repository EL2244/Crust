import Ledger.Claims
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Trees and paths, gaps and lists of forms -/
namespace PrunedLedger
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
theorem paths_sound (hP : P.Ok) (hH : Inj H) (t : Tag) {x π ls} (hx : x ≠ 0)
    (c : Climbs P (H t) x π (forest P (H t) ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] :=
  forest_climb hP.d (fun _ _ e => (hH.eq.1 e).2) (fun _ => hH.ne) hx c

theorem sibs_len (d l i) : (sibs h d l i).length = d := by
  induction d generalizing l i with
  | zero => rfl
  | succ d ih => unfold sibs; split <;> simp [ih]
theorem sibs_ok (d l i x) (hi : i < 2 ^ d) (hx : l[i]? = some x) :
    climb h x (sibs h d l i) = tree h d l ∧ spell (sibs h d l i) = i := by
  induction d generalizing l i with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    cases l <;> simp_all [sibs, climb, tree, spell]
  | succ d ih =>
    have hl : l ≠ [] := by rintro rfl; simp at hx
    unfold sibs; rw [tree_succ _ hl]; split
    · rename_i c
      obtain ⟨a, b⟩ := ih (l.take (2 ^ d)) i c (by rw [List.getElem?_take]; simpa [c] using hx)
      rw [climb_append, a, spell_concat, b]; simp [climb, side]
    · rename_i c
      obtain ⟨a, b⟩ := ih (l.drop (2 ^ d)) (i - 2 ^ d) (by rw [Nat.pow_succ] at hi; omega)
        (by rw [List.getElem?_drop, ← hx]; congr 1; omega)
      rw [climb_append, a, spell_concat, b, sibs_len]; simp [climb, side]; omega
theorem paths_complete (h : List Nat → Nat) {ls : List (List Nat)} {i x} (hm : ls.length ≤ 2 ^ P.d')
    (hi : i < ls.length) (hl : (ls.getD i []).length ≤ 2 ^ P.d) (hx : x ∈ ls.getD i []) :
    Climbs P h x (pathTo P h ls i x) (forest P h ls) ∧ index P (pathTo P h ls i x) = i := by
  have lt := List.idxOf_lt_length_of_mem hx
  obtain ⟨a, _⟩ := sibs_ok (h := h) P.d (ls.getD i []) _ x (lt.trans_le hl)
    (by rw [List.getElem?_eq_getElem lt]; simp)
  obtain ⟨b, c⟩ := sibs_ok (h := h) P.d' (ls.map (tree h P.d)) i (tree h P.d (ls.getD i []))
    (hi.trans_le hm) (by simp [List.getD, hi])
  refine ⟨⟨by simp [pathTo, sibs_len], ?_⟩, ?_⟩
  · rw [pathTo, climb_append, a, b]; rfl
  · rw [index, pathTo, List.drop_left' (sibs_len ..), c]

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
theorem ins_len (x l) : (ins x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [ins]
  | cons z l ih => unfold ins; split; simp; split <;> simp; omega
theorem mem_sort {y} {s : List Nat} : y ∈ s.foldr ins [] ↔ y ∈ s := by
  induction s <;> simp_all [mem_ins]
theorem sort_sorted (s : List Nat) : (s.foldr ins []).Pairwise (· < ·) := by
  induction s with | nil => simp | cons _ _ ih => exact ins_sorted ih
theorem sort_len (s : List Nat) : (s.foldr ins []).length ≤ s.length := by
  induction s with | nil => simp | cons x _ ih => exact (ins_len ..).trans (by simpa using ih)
theorem gaps_len (s : List Nat) : (gaps s).length ≤ s.length + 1 := by
  have := sort_len s; simp [gaps]; omega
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
theorem zip_find {q : Nat} : ∀ (l : List Nat) (a : Nat), a < q → q ∉ l →
    ∃ g ∈ (a :: l).zip (l ++ [0]), g.1 < q ∧ (q < g.2 ∨ g.2 = 0)
  | [], a, h, _ => ⟨(a, 0), by simp, h, .inr rfl⟩
  | b :: l, a, h, m => by
    simp only [List.mem_cons, not_or] at m
    by_cases c : q < b
    · exact ⟨(a, b), by simp, h, .inl c⟩
    · obtain ⟨g, m, r⟩ := zip_find l b (by omega) m.2
      exact ⟨g, by simp only [List.cons_append, List.zip_cons_cons]; exact List.mem_cons_of_mem _ m, r⟩
theorem gap_exists {s : List Nat} {q} (h0 : q ≠ 0) (hq : q ∉ s) :
    ∃ g ∈ gaps s, g.1 < q ∧ (q < g.2 ∨ g.2 = 0) :=
  zip_find _ 0 (by omega) fun m => hq (mem_sort.1 m)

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
theorem forms_sorted {α} (ch : List (List α)) : (forms ch).Pairwise fun x y => x.1 ≤ y.1 := by
  induction ch using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton ch b ih =>
    rw [forms_concat, List.pairwise_append]
    refine ⟨ih, by simp [List.pairwise_map, List.pairwise_of_forall], fun x hx y hy => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact (forms_lt hx).le
theorem mem_forms_take {α} {ch : List (List α)} {x ℓ} :
    x ∈ forms (ch.take ℓ) ↔ x ∈ forms ch ∧ x.1 < ℓ := by
  simp only [mem_forms, List.getElem?_take]; split <;> simp_all
@[simp] theorem pub_len (ch : WChain) : ch.pub.length = ch.length := by simp [WChain.pub]
theorem pub_concat (ch : WChain) (b) : WChain.pub (ch ++ [b]) = ch.pub ++ [b.map (·.toForm)] := by
  simp [WChain.pub]
theorem mem_shown {ch : Chain} {a} :
    a ∈ shown P ch ↔ ∃ x ∈ forms ch, ∃ p ∈ x.2.pairs, a = ⟨x.1 / P.E, x.2.e, p⟩ := by
  simp only [shown, List.mem_flatMap, List.mem_map, eq_comm]
theorem mem_F {ch : Chain} {f q} : q ∈ F P ch f ↔ ∃ a ∈ shown P ch, a.filed = (f, q) := by
  simp only [F, List.mem_map, List.mem_filter, decide_eq_true_eq, Shown.filed, Prod.mk.injEq, and_assoc]
theorem leaf_iff {ch : Chain} {w} :
    Leaf ch w ↔ ∃ x ∈ forms ch, (∃ p ∈ x.2.pairs, p.1 = w) ∨ w = x.2.cms := by
  simp only [Leaf, leaves, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton, mem_forms]
  constructor
  · rintro ⟨b, hb, Y, hY, r⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    exact ⟨(i, Y), ⟨b, hi, hY⟩, r⟩
  · rintro ⟨x, ⟨b, hb, hY⟩, r⟩; exact ⟨b, List.mem_of_getElem? hb, _, hY, r⟩
theorem ep_mul_le (ℓ) : ep P ℓ * P.E ≤ ℓ := (Nat.div_mul_le_self ..).trans (by omega)
theorem ep_le {ℓ h} (hl : ℓ ≤ h) : ep P ℓ ≤ h / P.E := Nat.div_le_div_right (by omega)
/-- an anchor reads final sets -/
theorem F_final (hP : P.Ok) {ch : Chain} {ℓ f q} (hf : f < ep P ℓ) : q ∈ F P (ch.take ℓ) f ↔ q ∈ F P ch f := by
  simp only [mem_F, mem_shown, mem_forms_take]
  constructor
  · rintro ⟨a, ⟨x, ⟨hx, _⟩, r⟩, e⟩; exact ⟨a, ⟨x, hx, r⟩, e⟩
  · rintro ⟨a, ⟨x, hx, p, hp, rfl⟩, e⟩
    refine ⟨_, ⟨x, ⟨hx, ?_⟩, p, hp, rfl⟩, e⟩
    have e : x.1 / P.E = f := congrArg Prod.fst e
    have := (Nat.div_lt_iff_lt_mul (k := P.E) (by have := hP.L; omega)).1 (e ▸ hf)
    exact this.trans_le (ep_mul_le ℓ)
theorem heights (hP : P.Ok) (ℓ) : ℓ + (P.E - P.L) ≤ (ep P ℓ + 2) * P.E := by
  have hL := hP.L
  have := Nat.div_add_mod (ℓ - 1 - P.L) P.E
  have := Nat.mod_lt (ℓ - 1 - P.L) (show 0 < P.E by omega)
  rw [Nat.add_mul, ep, Nat.mul_comm]; omega
end PrunedLedger
