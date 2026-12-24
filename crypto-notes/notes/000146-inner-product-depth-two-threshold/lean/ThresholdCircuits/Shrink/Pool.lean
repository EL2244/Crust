import ThresholdCircuits.Formulas.Totals
import ThresholdCircuits.Regions.Strings

/-!
# Summing over many strings

A formula is to sum over many strings, of which it knows only the total length. It cannot afford the size to guess all
the lengths at once, nor the degree to give each string as many cells as it might need. So it stores all strings one
after the other in a *pool*, and notes in one more cell for each string where it begins.
-/

noncomputable section

namespace ThresholdCircuits.Pool

open Finset

variable {A Ω ι E : Type} {code : Code A} {cells : Ω → ι → ℕ} {n B M Y s m : ℕ}

/-- The letters from position `i` up to position `j` of a stored string are a stored string. -/
theorem isString_extract {l : Ω → List A} (h : IsString code cells n l) (i j : ℕ) :
    ∃ n, IsString code cells n fun ω => (l ω).extract i j := by
  simp only [List.extract_eq_drop_take']
  induction h generalizing i j with
  | nil => exact ⟨0, by simpa using .nil⟩
  | cons ha _ ih =>
    obtain _ | j := j
    · exact ⟨0, by simpa using .nil⟩
    obtain _ | i := i
    exacts [⟨_, .cons ha (ih 0 j).choose_spec⟩, ih i j]

/-- The positions `cut i` divide a pool of the given length into strings of at most `B` letters. -/
abbrev Divides (B length : ℕ) (cut : Fin (n + 1) → ℕ) : Prop :=
  (cut 0 = 0 ∧ cut (.last n) = length) ∧ ∀ i : Fin n, cut i.castSucc ≤ cut i.succ ∧ cut i.succ ≤ cut i.castSucc + B

/-- The first `i` strings, one after the other. -/
def upTo (z : Fin n → Str A B) : Fin (n + 1) → List A := Fin.induction [] fun i l => l ++ (z i).1

section

variable (z : Fin n → Str A B)

@[simp] theorem upTo_zero : upTo z 0 = [] := rfl

@[simp] theorem upTo_succ (i : Fin n) : upTo z i.succ = upTo z i.castSucc ++ (z i).1 := rfl

theorem upTo_prefix (i : Fin (n + 1)) : upTo z i <+: upTo z (.last n) := by
  induction i using Fin.reverseInduction with
  | last => exact List.prefix_rfl
  | cast i ih => exact (List.prefix_append ..).trans (upTo_succ z i ▸ ih)

theorem length_upTo_last : (upTo z (.last n)).length = ∑ i, (z i).1.length := by
  simpa [sum_add_distrib] using (Fin.sum_univ_castSucc fun i => (upTo z i).length).symm.trans (Fin.sum_univ_succ _)

/-- The strings can be read off from the pool and the cuts. -/
theorem extract_upTo (i : Fin n) :
    (upTo z (.last n)).extract (upTo z i.castSucc).length (upTo z i.succ).length = (z i).1 := by
  rw [List.extract_eq_drop_take', ← List.prefix_iff_eq_take.1 (upTo_prefix z _), upTo_succ, List.drop_left]

end

/-- Every divided pool comes from some strings. -/
theorem Divides.exists_strings {pool : List A} {cut : Fin (n + 1) → ℕ} (h : Divides B pool.length cut) :
    ∃ z : Fin n → Str A B, upTo z (.last n) = pool ∧ ∀ i, (upTo z i).length = cut i := by
  obtain ⟨⟨start, stop⟩, steps⟩ := h
  let z (i : Fin n) : Str A B := ⟨pool.extract (cut i.castSucc) (cut i.succ), by have := steps i; simp; omega⟩
  have take (i : Fin (n + 1)) : upTo z i = pool.take (cut i) := by
    induction i using Fin.induction with
    | zero => rw [upTo_zero, start, List.take_zero]
    | succ i ih => rw [upTo_succ, ih, ← Nat.add_sub_of_le (steps i).1, List.take_add]
  have le (i : Fin (n + 1)) : cut i ≤ pool.length := stop ▸ Fin.monotone_iff_le_succ.2 (fun i => (steps i).1) i.le_last
  exact ⟨z, by simp [take, stop], fun i => by simp [take, le]⟩

variable [Fintype A]

/-- A sum over strings of total length at most `M` is a sum over a pool and its cuts. -/
theorem sum_eq {g : (Fin n → List A) → ℤ} (short : ∀ z, g z ≠ 0 → ∑ i, (z i).length ≤ M) (hM : M < Y) :
    ∑ z : Fin n → Str A B, g (fun i => (z i).1) = ∑ pool : Unit → Str A M, ∑ cut : Fin (n + 1) → Fin Y,
      (if Divides B (pool ()).1.length (cut ·) then 1 else 0) *
        g fun i => (pool ()).1.extract (cut i.castSucc) (cut i.succ) := by
  have fits (z : Fin n → Str A B) (ne : g (fun i => (z i).1) ≠ 0) (i : Fin (n + 1)) : (upTo z i).length ≤ M :=
    (upTo_prefix z i).length_le.trans ((length_upTo_last z).trans_le (short _ ne))
  rw [← Fintype.sum_prod_type']
  refine sum_bij_ne_zero (fun z _ ne => (fun _ => ⟨_, fits z ne (.last n)⟩, fun i => ⟨_, (fits z ne i).trans_lt hM⟩))
    (fun _ _ _ => mem_univ _) (fun z _ _ z' _ _ e => ?_) (fun ⟨pool, cut⟩ _ ne => ?_) fun z _ _ => ?_
  · refine funext fun i => Subtype.ext ?_
    rw [← extract_upTo z, ← extract_upTo z']
    exact congrArg (fun q : (Unit → Str A M) × (_ → Fin Y) => (q.1 ()).1.extract (q.2 i.castSucc) (q.2 i.succ)) e
  · obtain ⟨z, all, cuts⟩ := (ite_ne_right_iff.1 (left_ne_zero_of_mul ne)).1.exists_strings
    refine ⟨z, mem_univ _, ?_, Prod.ext (funext fun _ => Subtype.ext all) (funext fun i => Fin.ext (cuts i))⟩
    simpa only [← extract_upTo z, List.extract_eq_take_drop, all, cuts] using right_ne_zero_of_mul ne
  · rw [ite_eq_left ⟨⟨by simp, rfl⟩, fun i => by simpa using (z i).2⟩, one_mul]
    simp only [extract_upTo]

/-- The size of a formula that tests two cells. -/
def pairSize (Y : ℕ) : ℕ := Y ^ 2 * (2 * Y + 1 + 1) + 1

/-- The cuts can be checked two at a time. -/
theorem cheap_divides (B length : ℕ) (cut : Fin (n + 1) → ι) (small : ∀ ω i, cells ω (cut i) < Y) (hn : n < Y) :
    Cheap cells (Y * pairSize Y + 1) (4 * n + 5) fun ω =>
      if Divides B length fun i => cells ω (cut i) then 1 else 0 := by
  have test (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] (i j : Fin (n + 1)) :
      Cheap cells (pairSize Y) 4 fun ω => if P (cells ω (cut i)) (cells ω (cut j)) then 1 else 0 :=
    Cheap.branch (fun b => cut (bif b then i else j)) (fun _ _ => small ..) (s := 1) (m := 1)
      (f := fun a _ => if P (a true) (a false) then 1 else 0) fun _ => .const _ (by split_ifs <;> simp)
  have ends := test (fun a b => a = 0 ∧ b = length) 0 (.last n)
  have steps := Cheap.prod_univ fun i : Fin n => test (fun a b => a ≤ b ∧ b ≤ a + B) i.castSucc i.succ
  rw [Fintype.card_fin] at steps
  refine ((ends.mul steps).mono ?_ (by omega)).congr fun ω => ?_
  · linarith only [Nat.mul_le_mul_right (pairSize Y) (Nat.add_one_le_of_lt hn)]
  · rw [Fintype.prod_boole]
    split_ifs <;> first | rfl | tauto

/-- `g` has a small formula whenever the strings `e : E` lie in a pool, and cells `pos` say where they begin and end. -/
def CheapOnPool (code : Code A) (cells : Ω → ι → ℕ) (Y s m : ℕ) (g : Ω → (E → List A) → ℤ) : Prop :=
  ∀ (Ω' ι' : Type) (cells' : Ω' → ι' → ℕ) (φ : Ω' → Ω) (pool : Ω' → List A) (n : ℕ) (pos : E × Bool → ι'),
    (∀ i, IsCell cells' fun ω => cells (φ ω) i) → IsString code cells' n pool → (∀ ω k, cells' ω (pos k) < Y) →
    Cheap cells' s m fun ω => g (φ ω) fun e => (pool ω).extract (cells' ω (pos (e, false))) (cells' ω (pos (e, true)))

/-- **Summing over many strings costs degree only for their total length.** -/
theorem CheapOnPool.sum [Fintype E] [DecidableEq E] {g : Ω → (E → List A) → ℤ} (h : CheapOnPool code cells Y s m g)
    (short : ∀ ω z, g ω z ≠ 0 → ∑ e, (z e).length ≤ M) (hM : M < Y) (hE : Fintype.card E < Y)
    (hcode : code.length * code.base ≤ Y) (B : ℕ) :
    Cheap cells (Y * (Y * pairSize Y + 1 + s + Y * Y + Y * Y) + 1) (m + 5 * Fintype.card E + 6 + M * code.length)
      fun ω => ∑ z : E → Str A B, g ω fun e => (z e).1 := by
  let e := Fintype.equivFin E
  have overCuts : CheapOnStrings code cells (Y * pairSize Y + 1 + s + Y * Y) (m + 5 * Fintype.card E + 6)
      fun ω (pool : Unit → List A) => if (pool ()).length ≤ M then ∑ cut : Fin (Fintype.card E + 1) → Fin Y,
        (if Divides B (pool ()).length (cut ·) then 1 else 0) *
          g ω fun i => (pool ()).extract (cut (e i).castSucc) (cut (e i).succ) else 0 := by
    intro Ω' ι' cells' φ z hφ hz
    obtain ⟨n, hz⟩ := hz ()
    simp only [hz.length]
    by_cases hn : n ≤ M <;> simp only [hn, ite_true, ite_false]
    swap
    · exact .const 0
    let both (p : Ω' × (Fin (Fintype.card E + 1) → Fin Y)) := Sum.elim (cells' p.1) fun i => (p.2 i : ℕ)
    have old (i : ι') : IsCell both fun p => cells' p.1 i := .inl ⟨.inl i, fun _ => rfl⟩
    have divides := cheap_divides (cells := both) B n .inr (fun _ _ => Fin.isLt _) hE
    have summand := h _ _ both (φ ·.1) _ n (fun k => .inr (bif k.2 then (e k.1).succ else (e k.1).castSucc))
      (fun i => (hφ i).comp old) (hz.comp old) fun _ _ => Fin.isLt _
    refine (Cheap.sum_cells (.refl _) (divides.mul summand)).mono ?_ ?_ <;> rw [Fintype.card_fin]
    · gcongr; omega
    · omega
  refine ((overCuts.sum (ℓ := M) (fun ω z ne _ => (ite_ne_right_iff.1 ne).1) M).mono ?_ (by simp)).congr fun ω => ?_
  · simp only [Fintype.card_unit, pow_one, one_mul, mul_assoc]
    gcongr; omega
  · simp only [fun pool : Unit → Str A M => (pool ()).2, ite_true]
    exact ((e.symm.arrowCongr (.refl _)).sum_comp _).symm.trans (sum_eq (g := fun z => g ω fun i => z (e i))
      (fun z ne => (e.sum_comp _).ge.trans (short ω _ ne)) hM)

end ThresholdCircuits.Pool
