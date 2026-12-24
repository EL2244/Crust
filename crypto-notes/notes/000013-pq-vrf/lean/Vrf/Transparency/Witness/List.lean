import Vrf.Transparency.Main.List
/-! Witnesses for the list proof: a family with true and false lists, and three broken variants that let a false list pass. -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Function Finset Vrf.Vole Vrf.Math.Sumcheck

/-- Rows `(a, b)`, one key bit `k`, and the output `a·k + b`. -/
def toy : Circuit (Fin 2) Unit (Fin 5) where
  gate := ![.row 0, .row 1, .key (), .and 0 2, .xor [3, 1]]
  rank n := n
  rank_xor n l h := by fin_cases n <;> cases h; decide
  rank_and n a b h := by fin_cases n <;> cases h; decide
  depth := ![0, 0, 0, 1, 1]
  top := 1
  depth_le := by decide
  depth_xor n l h := by fin_cases n <;> cases h; decide
  depth_and n a b h := by fin_cases n <;> cases h; decide
  ands d := if d = 1 then [3] else []
  ands_nodup d := by split <;> simp
  mem_ands d n := by fin_cases n <;> by_cases h : d = 1 <;> simp [h, eq_comm]
  out := [4]
theorem toy_accepts {A : Type} [CommRing A] (k : Unit → A) (r : Fin 2 → A) : toy.Accepts k r ↔ r 0 * k () + r 1 = 0 := by
  have := toy.val_xor k r (n := 4) rfl
  simp [Circuit.Accepts, show toy.out = [4] from rfl, this, toy.val_and k r (n := 3) rfl, toy.val_row k r (n := 0) rfl,
    toy.val_row k r (n := 1) rfl, toy.val_key k r (n := 2) rfl]
abbrev size (ν : ℕ) : Size := ⟨ν, 1, 1, fun d => if d = 1 then 1 else 0, num⟩
variable (K : Type) [Field K] [Algebra F2 K] [Fintype K]
/-- The statement is a list of rows of any length, of which the first `2^ν` are read. The key commitment says `k = 1`. -/
def lists (ν : ℕ) : Lists K Unit (Fin 2) Unit (Fin 5) (size ν) where
  St := List (Bits (Fin 2))
  NQ := Empty
  NH := Unit
  quad _ := nofun
  high _ _ x := x () - 1
  key j x := x j
  circuit _ := toy
  rows s i := s.getD i 0
  top _ := rfl
  outs _ := rfl
  gates _ d := by simp only [toy]; split <;> rfl
omit [Fintype K] in
theorem true_iff (ν : ℕ) (s : List (Bits (Fin 2))) (x : Unit → K) :
    (lists K ν).True s x ↔ x () = 1 ∧ ∀ i : Fin (2 ^ ν), s.getD i 0 0 + s.getD i 0 1 = 0 := by
  simp only [Lists.True, lists, toy_accepts, sub_eq_zero, forall_const, IsEmpty.forall_iff, true_and]
  refine and_congr_right fun h => forall_congr' fun i => ?_
  rw [h, mul_one, ← map_add, map_eq_zero_iff _ (algebraMap F2 K).injective]
/-- The premises on degrees and bits hold. -/
theorem graded (ν : ℕ) : (lists K ν).rel.Graded 2 ∧ (lists K ν).rel.Boolean := by
  have : LineDeg 1 fun x : Unit → K => x () := fun w v => by
    simpa [mul_comm, Math.Sumcheck.IsPoly] using (Math.Sumcheck.IsPoly.const 1 (w ())).add (IsPoly.id.smul (v ()))
  refine ⟨((lists K ν).quadratic fun _ => this).2 2 le_rfl (fun _ => nofun) fun _ _ w v =>
    IsPoly.mono (Math.Sumcheck.IsPoly.sub (this w v) (.const _ _)) one_le_two, (lists K ν).bitwise fun s x _ h i => ?_⟩
  rw [show x i = 1 from sub_eq_zero.1 (h ()), one_pow]
/-- An honest run on two rows passes. -/
theorem honest : (lists K 1).rel.Holds ([1, 0], (lists K 1).say [1, 0] 1) 1 :=
  (lists K 1).complete _ _ ((true_iff K _ _ _).2 ⟨by simp, by decide⟩)
/-- A list with a false row is false for the proof system: every point is doomed. -/
theorem refused (a : Fin 2 → K) : (lists K 1).doom.False [1, ![1, 0]] () a := fun c x =>
  (lists K 1).doom_fails _ c a x fun h => absurd (((true_iff K _ _ _).1 h).2 1) (by decide)

/-- Broken: a list that is longer than `2^ν`. All requirements are met, and the third row is refused. -/
theorem long_list : (lists K 1).rel.Holds ([1, 0, ![1, 0]], (lists K 1).say [1, 0, ![1, 0]] 1) 1 ∧
    ¬ toy.Accepts (1 : Unit → F2) ![1, 0] :=
  ⟨(lists K 1).complete _ _ ((true_iff K _ _ _).2 ⟨by simp, by decide⟩), by rw [toy_accepts]; decide⟩

/-- All requirements but those in `drop` are met, on all pads and challenges. -/
def Passes {X R J W : Type} [Fintype W] {z : Size} (L : Lists K X R J W z) (drop : L.Req → Prop) (s : L.St) (w : Bits X) : Prop :=
  ∃ a : (z.Pad → K) → List K → Fin 2 → K, ∀ u (l : List K), l.length = z.steps.length + 1 → ∀ k, ¬ drop k →
    L.rel.high s () (Lists.told (a u) l) k (up w u) = 0
/-- Broken: without the last claim, messages of zeros pass for any circuit and any list. -/
theorem no_last {X R J W : Type} [Fintype W] {z : Size} (L : Lists K X R J W z) (s : L.St) (w : Bits X)
    (h : ∀ k, L.high s k (fun i => algebraMap F2 K (w i)) = 0) : Passes K L (· = .last) s w := by
  have := Lists.char2 K
  let a := fun (u : z.Pad → K) (l : List K) => (z.steps[l.length - 1]?).elim 0 (Lists.pads u)
  have zero : ∀ u l, L.hidden s u (Lists.told (a u) l) = ⟨0, 0, 0, 0⟩ := fun u l => by
    induction l with
    | nil => rfl
    | cons c l ih =>
      obtain _ | ⟨c', l⟩ := l
      · rfl
      simp only [Lists.told] at ih
      simp only [Lists.told, Lists.hidden, ih, Lists.told_length]
      simp only [a, List.length_cons, Nat.add_sub_cancel]
      cases z.steps[l.length]? with
      | none => rfl
      | some t => cases t <;> simp [Lists.hiddenStep, eqStep, plainStep, CharTwo.add_self_eq_zero]
  have shaped : ∀ u l, Lists.Shaped (z := z) (Lists.told (a u) l) := fun u l => by
    induction l with
    | nil => trivial
    | cons c l ih =>
      refine ⟨fun i => ?_, ih⟩
      simp only [a, Lists.told_length, List.length_cons, Nat.add_sub_cancel]
      cases z.steps[l.length]? with
      | none => exact fun _ => rfl
      | some t => exact fun hi => dif_neg (not_lt.2 hi)
  refine ⟨a, fun u l _ k hk => ?_⟩
  cases k with
  | base k => exact h k
  | product d => exact congrArg (·.req d) (zero u l)
  | last => exact absurd rfl hk
  | format => exact if_pos (shaped u l)
theorem steps_zero : (size 0).steps = [.weight 0, .inner 0, .ends 0, .mu 0] := by
  have : List.finRange ((size 0).lg 0) = [] := List.eq_nil_of_length_eq_zero (by simp [Size.lg])
  simp [Size.steps, Size.layer, List.finRange_succ, this]
/-- Broken: without `A·B = p′`, the false row `(1, 0)` passes. The prover says `p = 0` and gives the true A and B. -/
theorem no_product : Passes K (lists K 0) (∃ d, · = .product d) [![1, 0]] 1 ∧ ∀ x, ¬ (lists K 0).True [![1, 0]] x := by
  have := Lists.char2 K
  refine ⟨⟨fun u l => match l with
    | [_, _] => Lists.pads u (.inner 0)
    | [_, t, _] => ![t, 1] + Lists.pads u (.ends 0)
    | _ => 0, fun u l hl k hk => ?_⟩, fun x h => absurd (((true_iff K _ _ _).1 h).2 0) (by decide)⟩
  rw [steps_zero] at hl
  obtain ⟨e, d, c, b, a, rfl⟩ : ∃ e d c b a, l = [e, d, c, b, a] := by
    rcases l with _ | ⟨e, _ | ⟨d, _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | _⟩⟩⟩⟩⟩ <;> simp at hl ⊢
  cases k with
  | base k => simp [Lists.rel, lists, up]
  | product d => exact absurd ⟨d, rfl⟩ hk
  | format =>
    refine if_pos (?_ : Lists.Shaped (z := size 0) (Lists.told (K := K) _ [e, d, c, b, a]))
    simp [Lists.told, Lists.Shaped, steps_zero, Size.Step.size, Lists.pads, Fin.forall_fin_two]
  | last =>
    have y : ∀ d (n : Fin 5), (n = 4 → d ≠ 1) → (toy.expand d n : Fin 5 → K) = Pi.single n 1 := fun d n hn => by
      convert toy.expand_other (K := K) (d := d) (n := n) fun ⟨⟨l, h⟩, e⟩ => ?_
      fin_cases n <;> cases h
      exact hn rfl e.symm
    have x : ∀ d (n : Fin 5), n ≠ 4 → (toy.expand d n : Fin 5 → K) = Pi.single n 1 := fun d n hn => y d n (absurd · hn)
    have x0 := y 0 4 (by simp)
    have x1 : (toy.expand 1 4 : Fin 5 → K) = Pi.single 3 1 + Pi.single 1 1 := by
      simp [toy.expand_xor (n := 4) (d := 1) rfl rfl, x]
    have u0 : ∀ i : Fin ((size 0).lg 0) → Bool, (num i).val = 0 := fun i => by
      exact Nat.lt_one_iff.1 ((num i).2.trans_eq (by simp [Size.lg]))
    have f : ∀ w : Fin 5 → K, toy.factors 1 w 0 = (Pi.single 0 (toy.pass 1 w 3), Pi.single 2 1) := fun _ => by
      simp only [Circuit.factors, show toy.ands 1 = [3] from rfl, List.getElem?_cons_zero, show toy.gate 3 = .and 0 2 from rfl]
      congr!
    have i0 : ∀ k rows (r : Fin 0 → K), toy.input k rows r = ![mle (rows · 0) r, mle (rows · 1) r, k (), 0, 0] :=
      fun _ _ _ => by funext n; fin_cases n <;> rfl
    simp only [Lists.rel, Lists.told, Lists.last, Lists.opened, Lists.hidden, steps_zero, List.map, List.length, lists,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some, Lists.openStep, Lists.hiddenStep, u0, i0,
      ← sum_smul, sum_eqw, Fin.val_zero, zero_add, f]
    simp [Circuit.pass, Circuit.rest, Fin.sum_univ_five, x, x0, x1, dotProduct, add_assoc, CharTwo.add_self_eq_zero, up,
      Lists.table, mle_const, show toy.out = [4] from rfl, show toy.ands 1 = [3] from rfl, Matrix.vecHead, Matrix.vecTail]
end Vrf.Transparency.Witness
