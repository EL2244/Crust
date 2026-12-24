import NodeHiding.LookupRows
import NodeHiding.NodeProgram
/-! gadget_sat_case for an abstract gadget language. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open NodeHiding GadgetLang
variable {K F : Type} [Field K] [Field F] [Algebra K F] {b : Module.Basis (Fin 3) K F} {S : Setup K F}

/-- y is any advice; x are the words written at the public places.  Values of wires are their forms. -/
theorem gadget_sat_case {T : Text K F} {y A B C} (h : T.G b y S A B C) (ps : T.Pass b y) {x : Fin 8 → K}
    (pub : ∀ i : Fin 8, ((64, 168 + (i : ℕ)), x i) ∈ T.writes b y ∧ ¬ T.carry (64, 168 + i)) :
    Sat S (T.circ b A B C) x (T.fill (T.table b y)) ∧
      ∀ a, ip (T.forms b T.len a) (T.fill (T.table b y)) = T.vals b y T.len a :=
  ⟨Text.sat h ps pub, fun a => (ev_ip _ _).symm.trans (congrFun (Text.inv h ps _ le_rfl) a)⟩

/-- so the premises in T.G give the first part of the constraint premise of ZSC; T i is the text of id i, y the advice of a run -/
theorem gadget_sat_constraint {Id Rt Pf Dt Z As : Type} {e : ℕ} {R : Reg K F Id Rt Pf Dt Z e} {P : Prog K F Id Rt Pf Dt As _ e}
    (T : Id → Text K F) (y : _ → _ → _ → ℕ → Fin 3 → K) {A B C}
    (run : ∀ st inp d, R.hides st.1 → (∀ s, P.holds st inp d s) → let t := T st.1; let y := y st inp d
      t.G b y S A B C ∧ t.Pass b y ∧ P.table st inp d = t.fill (t.table b y) ∧
      ∀ i : Fin 8, ((64, 168 + (i : ℕ)), R.pub st inp d i) ∈ t.writes b y ∧ ¬ t.carry (64, 168 + i)) :
    PremC R P fun i => Sat S ((T i).circ b A B C) := fun st inp d h c => by
  obtain ⟨g, p, e, u⟩ := run st inp d h c
  rw [e]; exact Text.sat g p u

/-- the zone premise of ZSC holds if no gadget names a place in the zone -/
theorem gadget_zone {T : Text K F} {A B C}
    (pl : 64 ≤ T.one.1 ∧ ∀ n < T.len, ∀ w ∈ (T.g n).writes b 0 0, 64 ≤ w.1.1) : (T.circ b A B C).Z := Text.zone pl

/-- seven public words, a product into block 65, the assertion that it is word 2 -/
def toyText : Text K F := ⟨fun n => if n < 7 then .word (64, 169 + n) else if n = 7 then .mul 0 1 fun i => (65, i)
  else if n = 8 then .lin 0 [(1, 7), (-1, 2)] else .aZero 8, 10, (64, 168), fun _ r => r, 66, id,
  fun _ _ => True, fun _ => False, id⟩

/-- the premises hold for all advice, and Pass is the asserted equation -/
theorem gadget_sat_instance (y : ℕ → Fin 3 → K) : (toyText : Text K F).G b y S 0 0 0 ∧
    ((toyText : Text K F).Pass b y ↔ y 0 0 * y 1 0 = y 2 0) ∧ ∀ i : Fin 8,
      ((64, 168 + (i : ℕ)), (Fin.cons 1 fun i : Fin 7 => y i 0 : Fin 8 → K) i) ∈ (toyText : Text K F).writes b y := by
  have f : ∀ {p : ℕ → Prop}, (∀ n < (toyText : Text K F).len, p n) ↔
      p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 := by
    simp only [toyText, Nat.forall_lt_succ_right, and_assoc, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
  refine ⟨⟨?_, f.2 (by simp [toyText]), f.2 (by simp [toyText]), fun _ _ _ _ _ _ _ => ?_, fun _ _ => .inr trivial,
    fun _ _ _ => rfl, fun _ _ _ => (if_neg id).symm, f.2 (by simp [toyText]), fun _ => ⟨id, fun _ _ _ _ _ => False.elim⟩⟩,
    ?_, fun i => ?_⟩
  · simp [toyText, Text.writes, Gd.writes, List.range_succ, List.ofFn_succ]
  · simp only [app, Pi.zero_apply, zero_mul, sum_const_zero]
  · rw [Text.Pass, f]
    simp [toyText, Text.vals, Gd.val, ← map_mul, add_neg_eq_zero]
  · fin_cases i <;> simp [toyText, Text.writes, Gd.writes, List.range_succ] <;> rfl
end NodeHiding.HidingResults
