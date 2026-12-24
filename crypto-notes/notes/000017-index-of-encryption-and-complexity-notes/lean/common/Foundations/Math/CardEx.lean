import Foundations.Math.CardMaps

/-! Cardinality bounds, as powers of a single number, for properties formed by disjunction, quantifiers and
iteration. -/

noncomputable section

namespace Pke

variable {α β : Type} {U a b c n : ℕ}

/-- The elements reachable from those satisfying `P` by at most `d` rounds of the binary step `R`. -/
def Rounds (P : α → Prop) (R : α → α → α → Prop) : ℕ → α → Prop
  | 0, y => P y
  | d + 1, y => Rounds P R d y ∨ ∃ x, Rounds P R d x ∧ ∃ x', Rounds P R d x' ∧ R x x' y

theorem Rounds.mono {P : α → Prop} {R : α → α → α → Prop} {d d' : ℕ} {y : α} (h : Rounds P R d y) (hd : d ≤ d') :
    Rounds P R d' y := by
  induction hd with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem Rounds.base {P : α → Prop} {R : α → α → α → Prop} {d : ℕ} {y : α} (h : P y) : Rounds P R d y :=
  mono (d := 0) h d.zero_le

theorem Rounds.step {P : α → Prop} {R : α → α → α → Prop} {d d' e : ℕ} {x x' y : α} (h : Rounds P R d x)
    (h' : Rounds P R d' x') (hy : R x x' y) (hd : d < e) (hd' : d' < e) : Rounds P R e y :=
  mono (d := max d d' + 1) (.inr ⟨x, h.mono (le_max_left ..), x', h'.mono (le_max_right ..), hy⟩) (by omega)

namespace CardLe

theorem eq (hU : 2 ≤ U) {x : α} : CardLe U {y // y = x} 0 := (AtMost.singleton x).cardLe (a := 0) hU

theorem lt (hU : 2 ≤ U) (h : n ≤ U ^ a) : CardLe U {j // j < n} a := ((AtMost.Iio n).le h).cardLe hU

theorem mem (hU : 2 ≤ U) {s : Finset α} (h : s.card ≤ U ^ a) : CardLe U {x // x ∈ s} a :=
  ⟨hU, inferInstance, by simpa using h⟩

theorem or {p q : α → Prop} (h : CardLe U {x // p x} a) (h' : CardLe U {x // q x} b) :
    CardLe U {x // p x ∨ q x} (max a b + 1) :=
  (h.sum h').of_range (Sum.elim Subtype.val Subtype.val) fun y hy =>
    hy.elim (fun e => ⟨.inl ⟨y, e⟩, rfl⟩) fun e => ⟨.inr ⟨y, e⟩, rfl⟩

theorem ex' {p : α → Prop} {R : α → β → Prop} (h : CardLe U {x // p x} a)
    (h' : ∀ x, p x → CardLe U {y // R x y} b) : CardLe U {y // ∃ x, p x ∧ R x y} (a + b) :=
  (h.sigma fun x => h' x.1 x.2).of_range (fun z => z.2.1) fun y ⟨x, hx, hy⟩ => ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩

theorem ex {p : α → Prop} {R : α → β → Prop} (h : CardLe U {x // p x} a) (h' : ∀ x, CardLe U {y // R x y} b) :
    CardLe U {y // ∃ x, p x ∧ R x y} (a + b) := h.ex' fun x _ => h' x

theorem any {R : α → β → Prop} (h : CardLe U α a) (h' : ∀ x, CardLe U {y // R x y} b) :
    CardLe U {y // ∃ x, R x y} (a + b) :=
  (h.sigma h').of_range (fun z => z.2.1) fun y ⟨x, hy⟩ => ⟨⟨x, ⟨y, hy⟩⟩, rfl⟩

theorem rounds {P : α → Prop} {R : α → α → α → Prop} (h : CardLe U {y // P y} a)
    (h' : ∀ x x', CardLe U {y // R x x' y} b) (ha : a ≤ c) (hb : b < c) (d : ℕ) :
    CardLe U {y // Rounds P R d y} (3 ^ d * c) := by
  induction d with
  | zero => exact h.mono
  | succ d ih =>
    have : c ≤ 3 ^ d * c := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    exact (ih.or (ih.ex fun x => ih.ex (h' x))).mono (by rw [pow_succ, Nat.mul_right_comm]; omega)

/-- The elements satisfying a property can be given distinct numbers less than `n`. -/
theorem exists_injOn_lt {p : α → Prop} (h : CardLe U {x // p x} a) (hn : U ^ a ≤ n) :
    ∃ f : α → ℕ, Set.InjOn f {x | p x} ∧ ∀ x, f x < n := by
  obtain ⟨f, hf⟩ := h.exists_injOn (β := Fin n) (hn.trans (Nat.card_fin n).ge)
  exact ⟨fun x => f x, Fin.val_injective.comp_injOn hf, fun x => (f x).2⟩

end CardLe

end Pke
