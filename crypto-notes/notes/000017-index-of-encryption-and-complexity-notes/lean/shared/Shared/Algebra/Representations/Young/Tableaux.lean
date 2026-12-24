import Shared.Algebra.Representations.Young.Diagrams

/-! # Standard tableaux: contents, exchanging two entries, and removing the last -/

open Finset YoungDiagram

namespace StandardTableau

variable {n : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ}

section Basic

variable (T : StandardTableau n) {i j : Fin n}

theorem mem_shape {T : StandardTableau n} : c ∈ T.shape ↔ ∃ i, T.cell i = c := by simp [← mem_cells, shape]

theorem cell_mem_shape (i : Fin n) : T.cell i ∈ T.shape := mem_shape.2 ⟨i, rfl⟩

@[simp] theorem card_shape : T.shape.card = n := (card_image_of_injective _ T.injective).trans (card_fin n)

/-- The entries increase along rows and down columns. -/
theorem le_of_cell_le (h : T.cell i ≤ T.cell j) : i ≤ j := by
  obtain ⟨k, hk, he⟩ := T.exists_le j _ h
  exact T.injective he ▸ hk

instance : Finite (StandardTableau n) := by
  have h (T : StandardTableau n) (i : Fin n) : (T.cell i).1 < n ∧ (T.cell i).2 < n := by
    have := add_lt_card (T.cell_mem_shape i)
    rw [card_shape] at this
    omega
  refine Finite.of_injective (fun T i => ((⟨_, (h T i).1⟩ : Fin n), (⟨_, (h T i).2⟩ : Fin n))) fun S T he => ?_
  refine StandardTableau.ext (funext fun i => ?_)
  simpa [Prod.ext_iff] using congrFun he i

noncomputable instance : Fintype (StandardTableau n) := Fintype.ofFinite _

theorem card_ofShape (h : μ.card = n) : Fintype.card (OfShape n μ) = μ.numTableaux := by
  subst h
  exact Nat.card_eq_fintype_card.symm

theorem card_filter_shape (h : μ.card = n) : #{T : StandardTableau n | T.shape = μ} = μ.numTableaux := by
  rw [← card_ofShape h, Fintype.card_subtype]

theorem content_eq (i : Fin n) : T.content i = (T.cell i).2 - (T.cell i).1 := rfl

/-- A tableau is determined by the contents of its entries. -/
theorem content_injective : Function.Injective (content (n := n)) := by
  intro S T h
  have key (S T : StandardTableau n) (i : Fin n) (ih : ∀ j < i, S.cell j = T.cell j) (hle : S.cell i ≤ T.cell i) :
      S.cell i = T.cell i := by
    obtain ⟨j, hj, he⟩ := T.exists_le i _ hle
    rcases hj.lt_or_eq with hj | rfl
    · exact absurd (S.injective ((ih j hj).trans he)) hj.ne
    · exact he.symm
  refine StandardTableau.ext (funext fun i => ?_)
  induction hk : i.val using Nat.strong_induction_on generalizing i with | _ k ih => ?_
  have ih (j) (hj : j < i) := ih j.val (hk ▸ hj) j rfl
  have hi := congrFun h i
  rw [content_eq, content_eq] at hi
  rcases le_total (S.cell i).1 (T.cell i).1 with hle | hle
  · exact key S T i ih ⟨hle, by omega⟩
  · exact (key T S i (fun j hj => (ih j hj).symm) ⟨hle, by omega⟩).symm

/-- A cell between two cells holds an entry between their entries. -/
theorem exists_between (h₁ : T.cell i ≤ c) (h₂ : c ≤ T.cell j) : ∃ k, i ≤ k ∧ k ≤ j ∧ T.cell k = c := by
  obtain ⟨k, hk, rfl⟩ := T.exists_le j c h₂
  exact ⟨k, T.le_of_cell_le h₁, hk, rfl⟩

/-- Entries on the same diagonal differ by at least three. -/
theorem content_ne (h₁ : i.val < j) (h₂ : j.val ≤ i + 2) : T.content i ≠ T.content j := by
  intro h
  rw [content_eq, content_eq] at h
  have hlt : (T.cell i).1 < (T.cell j).1 :=
    not_le.1 fun hle => absurd (T.le_of_cell_le (i := j) (j := i) ⟨hle, by omega⟩) (not_le.2 h₁)
  obtain ⟨a, hia, haj, ha⟩ := T.exists_between (i := i) (j := j) (c := ((T.cell i).1, (T.cell j).2))
    ⟨le_rfl, by dsimp only; omega⟩ ⟨hlt.le, le_rfl⟩
  obtain ⟨b, hib, hbj, hb⟩ := T.exists_between (i := i) (j := j) (c := ((T.cell j).1, (T.cell i).2))
    ⟨hlt.le, le_rfl⟩ ⟨le_rfl, by dsimp only; omega⟩
  simp only [Prod.ext_iff] at ha hb
  obtain rfl | rfl | rfl | rfl | rfl : a = i ∨ a = j ∨ b = i ∨ b = j ∨ a = b := by omega
  all_goals omega

/-- Consecutive entries lie in the same row or column exactly when their contents differ by one. -/
theorem cell_le_cell_iff (h : i.val + 1 = j) :
    T.cell i ≤ T.cell j ↔ T.content j - T.content i = 1 ∨ T.content j - T.content i = -1 := by
  have hji : ¬T.cell j ≤ T.cell i := fun hle => by have := T.le_of_cell_le hle; omega
  have key (c) (h₁ : T.cell i ≤ c) (h₂ : c ≤ T.cell j) : T.cell i = c ∨ T.cell j = c := by
    obtain ⟨k, hik, hkj, rfl⟩ := T.exists_between h₁ h₂
    obtain rfl | rfl : k = i ∨ k = j := by omega
    all_goals simp
  have h₁ := key ((T.cell i).1 + 1, (T.cell i).2)
  have h₂ := key ((T.cell i).1, (T.cell i).2 + 1)
  simp only [Prod.le_def, Prod.ext_iff, content_eq] at h₁ h₂ hji ⊢
  omega

/-- The tableau with two consecutive entries exchanged, if they share neither a row nor a column. -/
def swap (i j : Fin n) (h : i.val + 1 = j) (hT : ¬T.cell i ≤ T.cell j) : StandardTableau n where
  cell := T.cell ∘ Equiv.swap i j
  injective := T.injective.comp (Equiv.injective _)
  exists_le a c hc := by
    obtain ⟨b, hb, rfl⟩ := T.exists_le _ c hc
    refine ⟨Equiv.swap i j b, ?_, by simp⟩
    have : ¬(a = i ∧ b = i) := by
      rintro ⟨rfl, rfl⟩
      exact hT (by simpa using hc)
    simp only [Equiv.swap_apply_def] at hb ⊢
    split_ifs at hb ⊢ <;> omega

@[simp] theorem cell_swap (h hT) : (T.swap i j h hT).cell = T.cell ∘ Equiv.swap i j := rfl

@[simp] theorem content_swap (h hT) : (T.swap i j h hT).content = T.content ∘ Equiv.swap i j := rfl

@[simp] theorem shape_swap (h hT) : (T.swap i j h hT).shape = T.shape :=
  eq_of_le_of_card_le (le_def.2 fun c hc => by obtain ⟨k, rfl⟩ := mem_shape.1 hc; exact T.cell_mem_shape _) (by simp)

/-- The reflection of a tableau in the main diagonal. -/
def transpose : StandardTableau n where
  cell i := (T.cell i).swap
  injective := Prod.swap_injective.comp T.injective
  exists_le i c hc := by
    obtain ⟨j, hj, he⟩ := T.exists_le i c.swap ⟨hc.2, hc.1⟩
    exact ⟨j, hj, congrArg Prod.swap he⟩

@[simp] theorem transpose_transpose : T.transpose.transpose = T := rfl

@[simp] theorem content_transpose (i : Fin n) : T.transpose.content i = -T.content i := (neg_sub _ _).symm

@[simp] theorem shape_transpose : T.transpose.shape = T.shape.transpose :=
  ext_mem fun c => by simp only [mem_transpose, mem_shape, transpose, Prod.swap_eq_iff_eq_swap]

end Basic

/-! ## The last entry -/

section Last

variable (T : StandardTableau (n + 1))

/-- The cell of the largest entry. -/
def last : ℕ × ℕ := T.cell (Fin.last n)

/-- The tableau without its largest entry. -/
def init : StandardTableau n where
  cell i := T.cell i.castSucc
  injective := T.injective.comp (Fin.castSucc_injective n)
  exists_le i c hc := by
    obtain ⟨j, hj, rfl⟩ := T.exists_le _ c hc
    exact ⟨⟨j, lt_of_le_of_lt (show j.val ≤ i from hj) i.2⟩, hj, rfl⟩

theorem last_mem_corners : T.last ∈ T.shape.corners := by
  refine mem_corners_iff_maximal.2 ⟨T.cell_mem_shape _, fun d hd hle => ?_⟩
  obtain ⟨i, rfl⟩ := mem_shape.1 hd
  exact congrArg T.cell (le_antisymm (Fin.le_last i) (T.le_of_cell_le hle))

theorem shape_init : T.init.shape = T.shape.erase T.last := by
  refine eq_of_le_of_card_le (le_def.2 fun c hc => ?_) ?_
  · obtain ⟨i, rfl⟩ := mem_shape.1 hc
    exact (YoungDiagram.mem_erase T.last_mem_corners).2
      ⟨T.cell_mem_shape _, T.injective.ne (Fin.castSucc_lt_last i).ne⟩
  · simpa using (YoungDiagram.card_erase_add_one T.last_mem_corners).le

theorem ext_init_last {S T : StandardTableau (n + 1)} (h₁ : S.init = T.init) (h₂ : S.last = T.last) : S = T :=
  StandardTableau.ext (funext (Fin.lastCases h₂ fun i => congrArg (·.cell i) h₁))

/-- A corner can be filled with a new largest entry. -/
theorem exists_init_eq (hc : c ∈ μ.corners) (S : StandardTableau n) (hS : S.shape = μ.erase c) :
    ∃ T : StandardTableau (n + 1), T.shape = μ ∧ T.last = c ∧ T.init = S := by
  have hmem (d) : (∃ i, S.cell i = d) ↔ d ∈ μ ∧ d ≠ c := by rw [← mem_shape, hS, YoungDiagram.mem_erase hc]
  have hcell (i) := (hmem _).1 ⟨i, rfl⟩
  refine ⟨⟨Fin.lastCases c S.cell, fun i j => ?_, fun i d hd => ?_⟩, ?_, by simp [last], by ext1; simp [init]⟩
  · cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [(hcell _).2, (hcell _).2.symm, S.injective.eq_iff]
  · cases i using Fin.lastCases with
    | last =>
      by_cases hdc : d = c
      · exact ⟨_, le_rfl, by simp [hdc]⟩
      · obtain ⟨j, hj⟩ := (hmem d).2 ⟨mem_of_le (by simpa using hd) (mem_of_mem_corners hc), hdc⟩
        exact ⟨j.castSucc, Fin.le_last _, by simpa⟩
    | cast i =>
      obtain ⟨j, hj, he⟩ := S.exists_le i d (by simpa using hd)
      exact ⟨j.castSucc, hj, by simpa⟩
  · refine eq_of_le_of_card_le (le_def.2 fun d hd => ?_) ?_
    · obtain ⟨i, rfl⟩ := mem_shape.1 hd
      cases i using Fin.lastCases <;> simp [(hcell _).1, mem_of_mem_corners hc]
    · rw [← YoungDiagram.card_erase_add_one hc, ← hS, card_shape, card_shape]

/-- A sum over the tableaux of a shape, split by the corner that holds the largest entry. -/
theorem sum_shape_succ {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (f : ℕ × ℕ → StandardTableau n → M) :
    ∑ T : StandardTableau (n + 1) with T.shape = μ, f T.last T.init =
      ∑ c ∈ μ.corners, ∑ S : StandardTableau n with S.shape = μ.erase c, f c S := by
  rw [sum_sigma']
  refine sum_bij (fun T _ => ⟨T.last, T.init⟩) (fun T hT => ?_) (fun S _ T _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
  · obtain rfl := (mem_filter.1 hT).2
    simp [last_mem_corners, shape_init]
  · exact ext_init_last (congrArg (·.2) h) (congrArg (·.1) h)
  · obtain ⟨hc, hS⟩ := mem_sigma.1 hp
    obtain ⟨T, h₁, h₂, h₃⟩ := exists_init_eq hc p.2 (mem_filter.1 hS).2
    exact ⟨T, by simpa, by rw [h₂, h₃]⟩

end Last

/-- A tableau can be continued to fill any diagram that contains its shape. -/
theorem exists_extension {m : ℕ} (S : StandardTableau m) (hS : S.shape ≤ μ) (hμ : μ.card = n) (hmn : m ≤ n) :
    ∃ T : StandardTableau n, T.shape = μ ∧ ∀ i, T.cell (Fin.castLE hmn i) = S.cell i := by
  induction n, hmn using Nat.le_induction generalizing μ with
  | base => exact ⟨S, eq_of_le_of_card_le hS (by simp [hμ]), fun _ => rfl⟩
  | succ n hmn ih =>
    obtain ⟨d, hd, hdS⟩ := exists_mem_notMem_of_card_lt_card (s := S.shape.cells) (t := μ.cells)
      (show S.shape.card < μ.card by rw [card_shape]; omega)
    obtain ⟨c, hc, hdc⟩ := exists_le_mem_corners hd
    obtain ⟨U, hU, hUS⟩ := ih (μ := μ.erase c)
      (le_def.2 fun e he => (YoungDiagram.mem_erase hc).2 ⟨hS he, fun h => hdS (mem_of_le (h ▸ hdc) he)⟩)
      (by have := YoungDiagram.card_erase_add_one hc; omega)
    obtain ⟨T, hT, -, rfl⟩ := exists_init_eq hc U hU
    exact ⟨T, hT, hUS⟩

instance : Unique (StandardTableau 0) where
  default := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  uniq _ := StandardTableau.ext (funext fun i => i.elim0)

theorem exists_shape_eq (h : μ.card = n) : ∃ T : StandardTableau n, T.shape = μ :=
  (exists_extension (default : StandardTableau 0)
    (le_def.2 fun _ hc => absurd hc (notMem_of_card_eq_zero (card_shape _))) h n.zero_le).imp fun _ => And.left

end StandardTableau

/-! ## The number of tableaux -/

namespace YoungDiagram

open StandardTableau

variable {μ ν : YoungDiagram}

theorem numTableaux_pos (μ : YoungDiagram) : 0 < μ.numTableaux := by
  obtain ⟨T, hT⟩ := exists_shape_eq (μ := μ) rfl
  exact card_filter_shape rfl ▸ card_pos.2 ⟨T, by simpa⟩

theorem numTableaux_of_card_eq_zero (h : μ.card = 0) : μ.numTableaux = 1 :=
  le_antisymm (card_filter_shape h ▸ card_le_one.2 fun _ _ _ _ => Subsingleton.elim _ _) μ.numTableaux_pos

/-- The branching rule for the number of tableaux. -/
theorem numTableaux_eq_sum_corners (h : μ.card ≠ 0) : μ.numTableaux = ∑ c ∈ μ.corners, (μ.erase c).numTableaux := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [← card_filter_shape hn, card_eq_sum_ones, sum_shape_succ μ fun _ _ => 1]
  refine sum_congr rfl fun c hc => ?_
  rw [← card_eq_sum_ones, card_filter_shape (by have := card_erase_add_one hc; omega)]

@[simp] theorem numTableaux_transpose (μ : YoungDiagram) : μ.transpose.numTableaux = μ.numTableaux := by
  rw [← card_filter_shape μ.card_transpose, ← card_filter_shape (μ := μ) rfl]
  refine card_bij' (fun T _ => T.transpose) (fun T _ => T.transpose) ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl <;>
    simp +contextual

end YoungDiagram
