import Proofs.ByteSwap
import Proofs.HistoryInterface
import LedgerSpec.TickHistory
/-! Sparse trees and files. -/
namespace PrimeDesign.SparseTrees
variable {E : Env} {C : Ev → Prop} {c : Cfg}
theorem sparse_nil (t : Tag) (d : Nat) : sparse t d [] = h .em [] := by cases d <;> rfl
theorem sparse_succ {t : Tag} {d : Nat} {l : List W} {r : W} (h1 : Ok E C (sparse t (d + 1) l) r) : Hs E C .em [] r ∨
    ∃ a b, Ok E C (sparse t d (l.take (2 ^ d))) a ∧ Ok E C (sparse t d (l.drop (2 ^ d))) b ∧ Hs E C t [a, b] r := by
  cases l with
  | nil => exact .inl (by simpa [sparse_nil] using h1)
  | cons x l =>
    simp only [sparse, ok_bind, ok_h] at h1
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    exact .inr ⟨a, b, ha, hb, h1⟩
theorem sparse_zero {t : Tag} {l : List W} {r : W} (h1 : Ok E C (sparse t 0 l) r) : Hs E C .em [] r ∨ l[0]? = some r := by
  cases l with
  | nil => exact .inl (by simpa [sparse_nil] using h1)
  | cons x l => simp only [sparse, ok_pure] at h1; exact .inr (by simp [h1])
theorem path_cons {t : Tag} {x s r : W} {i : Nat} {sibs : List W} (h1 : Ok E C (path t x i (s :: sibs)) r) :
    ∃ w, Ok E C (path t x i sibs) w ∧ Hs E C t (if i.testBit sibs.length then [s, w] else [w, s]) r := by
  simpa only [path, ok_bind, ok_h] using h1
/-- A path of the tree's depth ends at its place, or at an empty place. -/
theorem sparse_path (G : Good E C) {t : Tag} (ht : t ≠ .em) {x : W} {i : Nat} (sibs : List W) : ∀ {l : List W} {r : W},
    Ok E C (sparse t sibs.length l) r → Ok E C (path t x i sibs) r → Hs E C .em [] x ∨ l[i % 2 ^ sibs.length]? = some x := by
  induction sibs with
  | nil =>
    intro l r h1 h2
    simp only [path, ok_pure] at h2; subst h2
    simpa [Nat.mod_one] using sparse_zero h1
  | cons s sibs ih =>
    intro l r h1 h2
    obtain ⟨w, hw, h2⟩ := path_cons h2
    rcases sparse_succ h1 with h1 | ⟨a, b, ha, hb, h1⟩
    · exact absurd (G.hs h2 h1).1 ht
    have e := (G.hs h1 h2).2
    have hm : i % 2 ^ (sibs.length + 1) = i % 2 ^ sibs.length + 2 ^ sibs.length * (i.testBit sibs.length).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ sibs.length) with e | e <;> simp [e]
    have hlt : i % 2 ^ sibs.length < 2 ^ sibs.length := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [List.length_cons, hm]
    cases hb' : i.testBit sibs.length <;> simp only [hb', Bool.false_eq_true, ite_false, ite_true, List.cons.injEq, and_true] at e
    · obtain ⟨rfl, rfl⟩ := e
      refine (ih ha hw).imp id fun h3 => ?_
      rw [List.getElem?_take, ite_eq_left hlt] at h3; simpa using h3
    · obtain ⟨rfl, rfl⟩ := e
      refine (ih hb hw).imp id fun h3 => ?_
      rw [List.getElem?_drop] at h3; simpa [Nat.add_comm] using h3
theorem root_ok (G : Good E C) {t : Tag} (ht : t ≠ .em) {p : Pos} {d : Nat} {x r : W} {l : List W}
    (h1 : Ok E C (sparse t d l) r) (h2 : Ok E C (p.root t d x) r) : l[p.i]? = some x := by
  simp only [Pos.root, ok_bind, ok_need, ok_h] at h2
  obtain ⟨em, he, _, ⟨rfl, hi, hx⟩, h2⟩ := h2
  rcases sparse_path G ht _ h1 h2 with h3 | h3
  · exact absurd (h3.fn he) hx
  · rwa [Nat.mod_eq_of_lt hi] at h3
/-- In a file, a path of any length from a leaf ends at a leaf of the file. -/
theorem file_path (G : Good E C) {x : W} {m : List W} {i : Nat} (hx : Hs E C .yl m x) (d : Nat) : ∀ {l sibs : List W} {r : W},
    (∀ y ∈ l, ∃ m, Hs E C .yl m y) → Ok E C (sparse .yf d l) r → Ok E C (path .yf x i sibs) r → x ∈ l := by
  induction d with
  | zero =>
    intro l sibs r hl h1 h2
    cases sibs with
    | nil =>
      simp only [path, ok_pure] at h2; subst h2
      rcases sparse_zero h1 with h1 | h1
      · cases (G.hs hx h1).1
      · exact List.mem_of_getElem? h1
    | cons s sibs =>
      obtain ⟨w, _, h2⟩ := path_cons h2
      rcases sparse_zero h1 with h1 | h1
      · cases (G.hs h2 h1).1
      · obtain ⟨_, h3⟩ := hl _ (List.mem_of_getElem? h1); cases (G.hs h2 h3).1
  | succ d ih =>
    intro l sibs r hl h1 h2
    cases sibs with
    | nil =>
      simp only [path, ok_pure] at h2; subst h2
      rcases sparse_succ h1 with h1 | ⟨a, b, _, _, h1⟩ <;> cases (G.hs hx h1).1
    | cons s sibs =>
      obtain ⟨w, hw, h2⟩ := path_cons h2
      rcases sparse_succ h1 with h1 | ⟨a, b, ha, hb, h1⟩
      · cases (G.hs h2 h1).1
      have e := (G.hs h1 h2).2
      split at e <;> simp only [List.cons.injEq, and_true] at e <;> obtain ⟨rfl, rfl⟩ := e
      · exact List.mem_of_mem_drop (ih (fun y hy => hl y (List.mem_of_mem_drop hy)) hb hw)
      · exact List.mem_of_mem_take (ih (fun y hy => hl y (List.mem_of_mem_take hy)) ha hw)
theorem all2_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h1 : All2 R l m) : ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h1 with
  | nil => simp
  | cons h1 _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨a, ha, h2⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h2⟩
theorem gap {u v x top : W} (hu : u < x) (hv : x < v) (z : List W) : ∀ p, (p :: z).Pairwise (· ≤ ·) → (u, v) ∈ (p :: z).zip (z ++ [top]) → x ∉ p :: z := by
  induction z with
  | nil => intro p _ hm; simp at hm ⊢; obtain ⟨rfl, _⟩ := hm; bv_omega
  | cons q z ih =>
    intro p hp hm
    rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at hm
    have ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases hm with hm | hm
    · cases hm
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · bv_omega
      rcases List.mem_cons.mp hx with rfl | hx
      · bv_omega
      · have := (List.pairwise_cons.mp h2).1 _ hx; bv_omega
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := h1 _ (List.of_mem_zip hm).1; bv_omega
      · exact ih q h2 hm hx
theorem sorted_le (l : List W) : (sorted l).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : W => decide (a ≤ b)) (fun a b d h1 h2 => by simp at *; bv_omega) (fun a b => by simp; bv_omega) l).imp (by simp)
/-- A leaf of a file: nothing filed lies between; a nonzero left word is filed. -/
theorem file_leaf (G : Good E C) {ws sibs : List W} {z z' y r : W} {i : Nat} (h1 : Ok E C (file ws) r) (hy : Hs E C .yl [z, z'] y)
    (h2 : Ok E C (path .yf y i sibs) r) : (∀ x, z < swap x → swap x < z' → x ∉ ws) ∧ ∀ x, swap x = z → x ≠ 0 → x ∈ ws := by
  simp only [file, ok_bind, ok_mapM, ok_h] at h1
  obtain ⟨ls, hl, h1⟩ := h1
  obtain ⟨⟨u, v⟩, hg, h3⟩ := all2_mem hl y (file_path G hy _ (fun y hy => let ⟨_, _, h3⟩ := all2_mem hl y hy; ⟨_, h3⟩) h1 h2)
  have e := (G.hs hy h3).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨fun x hu hv hx => gap hu hv _ 0 (List.pairwise_cons.mpr ⟨fun a _ => by bv_omega, sorted_le _⟩) hg
    (List.mem_cons_of_mem _ (List.mem_mergeSort.mpr (List.mem_map_of_mem hx))), fun x e hz => ?_⟩
  rcases List.mem_cons.mp (List.of_mem_zip hg).1 with h4 | h4
  · exact absurd (swap_inj (e.trans (h4.trans swap_zero.symm))) hz
  · obtain ⟨y, hy, k⟩ := List.mem_map.mp (List.mem_mergeSort.mp h4); exact swap_inj (k.trans e.symm) ▸ hy
end PrimeDesign.SparseTrees
