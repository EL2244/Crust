import PathHiding.Garbling.Gates
import PathHiding.Reductions.Alike
import PathHiding.Reductions.Small

/-!
# A garbled circuit reveals only its outputs (Lemma 10.6(b))

The simulation is a garbling in which every table is constant. We make the tables constant one rank at a time. Once a
gate is constant, its inactive key is no longer encrypted anywhere. The pads of that key then look uniform, and they hide
the inactive rows of the gates that follow. When all tables are constant, the permute bits hide the constants perfectly,
except at the outputs.

The paper replaces the inactive rows by uniform strings. Here the simulator is the garbling algorithm itself.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace PathHiding.Garbling
open Complexity Cryptography

@[small_rule] theorem card_row {B : ℕ} : AtMost B 4 (Nat.card Row) := (AtMost.const 4).of_le (by simp)

variable {i j k : ℕ}

section Keys
open Classical
variable {Γ : Type} {N : ℕ} {pad : Str N → Γ → Pads N} {wiring : Γ → Wiring Γ} {table table' : Γ → Row → F2}
  {ν : Γ → F2} {done : Γ → Prop}

/-- The key for the select bit `α` of the gate `v` is inactive, and `v` is one of the gates that are `done`. -/
private def Unused (done : Γ → Prop) (ν : Γ → F2) (ω : Γ → GateSecret N) (v : Γ) (α : F2) : Prop :=
  done v ∧ α ≠ (ω v).1 + ν v

/-- Adds `y` to the unused keys. -/
private def rekey (done : Γ → Prop) (ν : Γ → F2) (ω : Γ → GateSecret N) (y : Γ × F2 → Str N) : Γ → GateSecret N :=
  fun v => ((ω v).1, fun α => (ω v).2 α + if Unused done ν ω v α then y (v, α) else 0)

/-- The unused keys may be drawn last. -/
private theorem law_rekey [Finite Γ] {X : Type} (done : Γ → Prop) (ν : Γ → F2) (F : (Γ → GateSecret N) → X) :
    law F = (unif _).bind fun ω => law fun y => F (rekey done ν ω y) := by
  have twice (y : Γ × F2 → Str N) : Function.Involutive (rekey done ν · y) := fun ω =>
    funext fun v => Prod.ext rfl (funext fun α => LinearBits.add_add_cancel_right _ _)
  exact ((congrArg (unif _).bind (funext fun y => law_comp (law_bijective (twice y).bijective) F)).trans
    (Law.bind_const _ _)).symm.trans (Law.bind_comm _ _ _)

/-- The garbled circuit as a function of all the pads. -/
private def ofPads (wiring : Γ → Wiring Γ) (table : Γ → Row → F2) (ω : Γ → GateSecret N) (p : Γ × F2 → Γ → Pads N) :
    Γ → GarbledGate N := fun g => garbleWith (fun v α => p (v, α) g) ω g (wiring g) (table g)

/-- The inactive key of a constant gate affects the garbling only through its pads. -/
private theorem garble_rekey (constant : ∀ g, done g → ∀ a, table g a = ν g) (ω : Γ → GateSecret N) (y : Γ × F2 → Str N) :
    garble pad wiring table (rekey done ν ω y) = ofPads wiring table ω fun v => pad ((rekey done ν ω y v.1).2 v.2) := by
  have same (g : Γ) (a : Row) : label (rekey done ν ω y g) (table g a) = label (ω g) (table g a) := by
    have used : ¬Unused done ν ω g ((ω g).1 + table g a) := fun h => h.2 (by rw [constant g h.1])
    simp only [label, rekey, ite_eq_right used, add_zero]
  funext g
  simp only [garble, garbleGate, garbleWith, same]
  rfl

/-- Two tables with the same values differ only in inactive rows. If the predecessors are done, then each such row has a
pad from an unused key, and the difference can be moved into that pad. -/
private theorem exists_shift (values : HasValues wiring table ν) (values' : HasValues wiring table' ν)
    (ready : ∀ g, table g ≠ table' g → (wiring g).2.1 = 1 → ∀ side, done ((wiring g).1 side)) (ω : Γ → GateSecret N) :
    ∃ Δ : Γ × F2 → Γ → Pads N, (∀ v, ¬Unused done ν ω v.1 v.2 → Δ v = 0) ∧
      ∀ p, ofPads wiring table' ω p = ofPads wiring table ω fun v => p v + Δ v := by
  let plain (t : Γ → Row → F2) (g : Γ) (row : Row) : Label N :=
    label (ω g) (t g fun side => (ω ((wiring g).1 side)).1 + row side)
  have inactive (g : Γ) (row : Row) : ∃ side, plain table g row ≠ plain table' g row →
      (wiring g).2.1 = 1 ∧ Unused done ν ω ((wiring g).1 side) (row side) := by
    by_cases active : (wiring g).2.1 = 1 → ∀ side, (ω ((wiring g).1 side)).1 + row side = ν ((wiring g).1 side)
    · exact ⟨0, fun ne => (ne (congrArg (label (ω g)) ((values g _ active).trans (values' g _ active).symm))).elim⟩
    · obtain ⟨inner, some⟩ := Classical.not_imp.1 active
      obtain ⟨side, wrong⟩ := Classical.not_forall.1 some
      exact ⟨side, fun ne => ⟨inner, ready g (fun eq => ne (congrArg (label (ω g)) (congrFun eq _))) inner side,
        fun eq => wrong (by rw [eq, LinearBits.add_add_cancel_left])⟩⟩
  choose side inactive using inactive
  let Δ (v : Γ × F2) (g : Γ) : Pads N := fun row s =>
    if Unused done ν ω v.1 v.2 ∧ s = side g row then plain table g row + plain table' g row else 0
  have total (g : Γ) (row : Row) :
      mask (wiring g) (fun s => Δ ((wiring g).1 s, row s) g) row = plain table g row + plain table' g row := by
    by_cases same : plain table g row = plain table' g row
    · simp only [mask, Δ, same, LinearBits.add_self, ite_self, Finset.sum_const_zero]
    · obtain ⟨inner, unused⟩ := inactive g row same
      exact (ite_eq_left inner).trans ((Finset.sum_eq_single (side g row) (fun _ _ ne => ite_eq_right fun h => ne h.2)
        fun h => (h (Finset.mem_univ _)).elim).trans (ite_eq_left ⟨unused, rfl⟩))
  have additive (wi : Wiring Γ) (p q : F2 → Pads N) (row : Row) : mask wi (p + q) row = mask wi q row + mask wi p row := by
    unfold mask
    split_ifs
    · exact Finset.sum_add_distrib.trans (add_comm _ _)
    · exact (add_zero _).symm
  refine ⟨Δ, fun v used => funext fun _ => funext fun _ => funext fun _ => ite_eq_right fun h => used h.1,
    fun p => funext fun g => Prod.ext (funext fun row => ?_) rfl⟩
  change plain table' g row + _ = plain table g row +
    mask (wiring g) ((fun s => p ((wiring g).1 s, row s) g) + fun s => Δ ((wiring g).1 s, row s) g) row
  rw [additive, total, ← add_assoc, LinearBits.add_add_cancel_left]

/-- If all tables are constant, then the permute bits hide the constants of the gates that are not outputs. -/
theorem law_garble_constant [Finite Γ] {ν ν' : Γ → F2} (outputs : ∀ g, (wiring g).2.2 = 1 → ν g = ν' g) :
    law (garble pad wiring fun g _ => ν g) = law (garble pad wiring fun g _ => ν' g) := by
  rw [← law_comp (law_add_right fun g => ((ν' g + ν g, 0) : GateSecret N)) (garble pad wiring fun g _ => ν g)]
  refine law_congr fun ω => funext fun g => Prod.ext ?_ ?_
  · simp only [garble, garbleGate, garbleWith, label, Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply, add_zero,
      add_assoc, LinearBits.add_self]
  · refine ite_congr rfl (fun output => ?_) fun _ => rfl
    simp only [Pi.add_apply, Prod.fst_add, outputs g output, LinearBits.add_self, add_zero]

/-- A pad whose key is uniform hides a fixed shift. -/
private theorem shift_pad : ∃ e, ∀ {A : Budget} {N : ℕ} {Y : Type} [Bits Y] [AddCommGroup Y] [LinearBits Y] [Finite Y]
    {pad : Str N → Y}, law pad ∼[A, i] unif Y → AtMost A.size j (len Y) → ∀ (unused : Prop) (key : Str N) (Δ : Y),
      (¬unused → Δ = 0) → (law fun y => pad (key + if unused then y else 0)) ∼[A, e]
        law fun y => pad (key + if unused then y else 0) + Δ :=
  ⟨_, fun {_ _ _ _ _ _ _ pad} secure short unused key Δ zero => .by_cases unused
    (fun h => (secure.trans ((secure.map (· + Δ) (Small.id.add .const short)).symm.congr (law_add_right Δ).symm rfl)).congr
      (by simpa only [ite_eq_left h] using law_comp (law_add_left key) pad)
      (by simpa only [ite_eq_left h, law_map] using law_comp (law_add_left key) (pad · + Δ)))
    fun h => .of_eq (by simp only [zero h, add_zero])⟩

/-- The tables of gates whose predecessors are constant may be changed, if the values stay the same. -/
private theorem change_tables : ∃ e, ∀ {A : Budget} {N : ℕ} {Γ : Type} [Finite Γ] {pad : Str N → Γ → Pads N},
    law pad ∼[A, i] unif _ → N ≤ A.size → AtMost A.size j (Nat.card Γ) →
    ∀ {wiring : Γ → Wiring Γ} {table table' : Γ → Row → F2} {ν : Γ → F2} (done : Γ → Prop),
      HasValues wiring table ν → HasValues wiring table' ν →
      (∀ g, done g → ∀ a, table g a = ν g) → (∀ g, done g → ∀ a, table' g a = ν g) →
      (∀ g, table g ≠ table' g → (wiring g).2.1 = 1 → ∀ side, done ((wiring g).1 side)) →
        law (garble pad wiring table) ∼[A, e] law (garble pad wiring table') := by
  apply Exists.intro
  intro A N Γ _ pad secure short few wiring table table' ν done values values' constant constant' ready
  choose Δ support shift using exists_shift (N := N) values values' ready
  have pads (ω : Γ → GateSecret N) := Alike.pi (.card_prod (few.mul .card_F2)) fun v : Γ × F2 =>
    shift_pad.choose_spec secure (.len_pi few fun _ => .len_pi card_row fun _ => .len_pi .card_F2 fun _ =>
      .len_prod (.add .len_F2 (.len_pi (.card_fin (.of_le_base short)) fun _ => .len_F2)))
      (Unused done ν ω v.1 v.2) ((ω v.1).2 v.2) (Δ ω v) (support ω v)
  simp only [← law_pi_eq_pi] at pads
  exact (Alike.fix fun ω => ((pads ω).map (ofPads wiring table ω) (by small)).congr
    (law_congr (garble_rekey constant ω)) (law_congr fun y => (garble_rekey constant' ω y).trans (shift ω _))).congr
    (law_rekey done ν _) (law_rekey done ν _)

end Keys

/-- **Lemma 10.6(b).** A garbled circuit looks like the garbling of any constants that are right at the outputs. -/
theorem garble_alike : ∃ e, ∀ {A : Budget} {N n : ℕ} {Γ : Type} [Finite Γ] {pad : Str N → Γ → Pads N},
    law pad ∼[A, i] unif _ → N ≤ A.size → AtMost A.size j (Nat.card Γ) → AtMost A.size k n →
    ∀ {wiring : Γ → Wiring Γ} {rank : Γ → ℕ} {table : Γ → Row → F2} {ν ν' : Γ → F2},
      Ranked wiring rank n → HasValues wiring table ν → (∀ g, (wiring g).2.2 = 1 → ν g = ν' g) →
        law (garble pad wiring table) ∼[A, e] law (garble pad wiring fun g _ => ν' g) := by
  apply Exists.intro
  intro A N n Γ _ pad secure short few depth wiring rank table ν ν' ranked values outputs
  let mixed (m : ℕ) (g : Γ) (a : Row) : F2 := if rank g < m then ν g else table g a
  have same (m : ℕ) : HasValues wiring (mixed m) ν := fun g a h => by simp only [mixed, values g a h, ite_self]
  have step (m : ℕ) := change_tables.choose_spec secure short few (rank · < m) (same m) (same (m + 1))
    (fun _ h _ => ite_eq_left h) (fun _ h _ => ite_eq_left (Nat.lt_succ_of_lt h)) fun g ne inner side =>
      (ranked.predecessor g inner side).trans_le <| Nat.le_of_not_lt fun high =>
        ne (funext fun _ => (ite_eq_right (by omega)).trans (ite_eq_right (by omega)).symm)
  have first : mixed 0 = table := funext fun _ => funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  have last : mixed n = fun g _ => ν g := funext fun g => funext fun _ => ite_eq_left (ranked.lt g)
  have chain := Alike.hybrid (fun m => law (garble pad wiring (mixed m))) depth fun m _ => step m
  rw [first, last, law_garble_constant outputs] at chain
  exact chain

end PathHiding.Garbling
