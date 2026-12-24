import Foundations.Prob.Sample
import Foundations.Prob.Part
import ManyRounds.Cipher.Invertible
import ManyRounds.Hint.Slots

/-! # Which entry of the target a plaintext uses

The entry is the sum of two words. One comes from the input that is asked about. The other comes from the position and is
uniform. So a plaintext from another position meets a mask only by chance, and one from the same position meets the mask
of a negative question only if it is the mask of another question about the same line. -/

noncomputable section
namespace ManyRounds.Freshness
open Pke Finset Function Classical

open Lists

variable {D u R n j : ℕ} {C : Design D u} {τ : Test D n} {key : C.Key R}

/-- The input of the target, if x is the state in round j. -/
def aim (τ : Test D n) (key : C.Key R) (j : ℕ) (x : State D C.K) : Word C.K := C.round j (key.layer j) x τ.target

theorem aim_congr {x z : State D C.K} (h : ∀ γ, C.column j γ = τ.column ∨ C.column j γ = τ.partner → x γ = z γ) :
    aim τ key j x = aim τ key j z :=
  halves_ext τ.half (C.round_congr fun γ hγ => h γ (.inl (hγ.trans (Cell.fedBy_self ..))))
    (C.round_congr fun γ hγ => h γ (.inr (hγ.trans (Cell.fedBy_other ..))))

theorem aim_add_single {x : State D C.K} {γ : Cell D} (empty : x γ = 0) (w : Word C.K) :
    aim τ key j (x + Pi.single γ w) = aim τ key j x + aim τ key j (Pi.single γ w) :=
  congrFun (C.round_add fun γ' => if h : γ' = γ then .inl (h ▸ empty) else .inr (Pi.single_eq_of_ne h _)) _

theorem pr_half_of_sbox (S : SBox C.K) (s : Fin 2) (v : C.K) : (unif (Word C.K)).pr (fun a => S.1 a s = v) = 1 / 2 ^ u := by
  rw [pr_eq_of_unif ((law_equiv S.1 fun y : Word C.K => y s).trans (law_apply (K := fun _ => C.K) s)), C.K.card]
  simp

variable (large : Large R D u)
include large

theorem spare_eq_spare {c c' : Fin D} {k k' : Fin 4} : C.spare j c k = C.spare j c' k' ↔ c = c' ∧ k = k' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain rfl : c = c' := by simpa only [large.column_spare] using congrArg (C.column j) h
  exact ⟨rfl, large.spare_injective j c h⟩

theorem partner_ne (τ : Test D n) : τ.partner ≠ τ.column := large.partner_ne _ _

/-- A position adds the same word to the entries of all inputs that leave its two cells empty. -/
theorem aim_place {b : State D C.K} (first : b (τ.shiftCell C j) = 0) (second : b (C.spare j τ.partner 0) = 0)
    (w : Word C.K × Word C.K) : aim τ key j (τ.place j w b) = aim τ key j b +
      (aim τ key j (Pi.single (τ.shiftCell C j) w.1) + aim τ key j (Pi.single (C.spare j τ.partner 0) w.2)) := by
  have ne : C.spare j τ.partner 0 ≠ τ.shiftCell C j := fun h => partner_ne large τ ((spare_eq_spare large).1 h).1
  rw [Test.place, aim_add_single (by simp [second, Pi.single_eq_of_ne ne]), aim_add_single first, add_assoc]

/-- That word is uniform. -/
theorem pr_aim_le (τ : Test D n) (key : C.Key R) (j : ℕ) {b : State D C.K} (first : b (τ.shiftCell C j) = 0)
    (second : b (C.spare j τ.partner 0) = 0) (y : Word C.K) :
    (unif (Word C.K × Word C.K)).pr (fun w => y = aim τ key j (τ.place j w b)) ≤ 1 / 4 ^ u := by
  let solves (γ : Cell D) (s : Fin 2) (a : Word C.K) : Prop := (key.layer j γ).1 a s =
    (y s - aim τ key j b s) / C.matrix j (τ.target s) s (τ.target (s + 1)) (γ 0)
  refine (Law.pr_mono _ fun w h => ?_).trans
    ((pr_unif_and (solves (τ.shiftCell C j) τ.half) (solves (C.spare j τ.partner 0) (τ.half + 1))).trans ?_).le
  · rw [aim_place large first second] at h
    have ne := partner_ne large τ
    constructor <;>
    · refine (eq_div_iff ((C.suitable _ _ _).entry_ne_zero _ _)).2 ?_
      rw [h, Pi.add_apply, add_sub_cancel_left, mul_comm]
      simp only [aim, Pi.add_apply, C.round_single, Test.shiftCell, large.column_spare, Test.target, Cell.fedBy_self,
        Cell.fedBy_other, ite_eq_right ne, ite_eq_right ne.symm, ite_true, add_zero, zero_add]
  · rw [pr_half_of_sbox, pr_half_of_sbox, div_mul_div_comm, ← mul_pow]
    norm_num

variable {L : Lists C R} {P : L.Placement j} {pools : L.Pools j}

theorem input_eq_zero (e : L.Question j) {γ : Cell D} (h : C.column j γ = e.test.partner) : e.input γ = 0 := by
  obtain ⟨β, column, σ, -, one, same⟩ := e.asks.2.2
  have ne {β : Cell D} (column : C.column j β = e.test.column) : γ ≠ β :=
    fun eq => partner_ne large e.test (by rw [← h, eq, column])
  rw [same, update_of_ne (ne column), Pi.single_eq_of_ne (ne (large.column_spare ..))]

/-- The position whose words a request uses. -/
def owner (choice : L.Mask j → Fin (numPositions R D u j)) : L.Slot j → Option (Position R D u j)
  | .inl m | .inr (.companion m _, _) => some (m.1.test, m.2, choice m)
  | .inr (.reference π _ _, _) => some π
  | .inr (.probe _ _ _, _) => none

/-- What the request has in the columns c and ν, apart from these words. -/
def base (key : C.Key R) : L.Slot j → State D C.K
  | .inl m => m.1.input
  | .inr (.companion m β, _) => if β (m.1.test.half + 1) = m.1.test.partner then 0
      else m.1.input + Pi.single (C.spare j m.1.test.partner 1) (key.oneSided j m.1.test.partner m.1.test.half)
  | .inr (.reference π a _, _) => Pi.single (C.spare j π.1.column 0) a
  | .inr (.probe _ _ _, _) => 0

omit large in
theorem selected_congr (choice : L.Mask j → Fin (numPositions R D u j)) (σ : L.Slot j)
    (w w' : Position R D u j → Word C.K × Word C.K) (h : ∀ π, owner choice σ = some π → w π = w' π) :
    Placement.selected (choice, w) key pools σ = Placement.selected (choice, w') key pools σ := by
  rcases σ with m | ⟨⟨m, β⟩ | ⟨π, a, _⟩ | ⟨β, a, _⟩, i⟩
  iterate 3
    simp only [Placement.selected, Placement.request, Placement.requestAt, Placement.mask, Placement.detour,
      Placement.position, h _ rfl]
  rfl

/-- A plaintext at a position uses the entry that its base input has there. -/
theorem aim_selected (served : P.Served key pools) {σ : L.Slot j} {π : Position R D u j} (h : owner P.1 σ = some π) :
    aim π.1 key j (key.state j (P.selected key pools σ)) = aim π.1 key j (π.1.place j (P.2 π) (base key σ)) ∧
      base key σ (π.1.shiftCell C j) = 0 ∧ base key σ (C.spare j π.1.partner 0) = 0 := by
  have met := (mem_candidates.1 (pick_mem (served.found σ))).2
  have ne := partner_ne large π.1
  have empty {c c' : Fin D} {k k' : Fin 4} (h : ¬(c = c' ∧ k = k')) (a : Word C.K) :
      (Pi.single (C.spare j c' k') a : State D C.K) (C.spare j c k) = 0 :=
    Pi.single_eq_of_ne (fun same => h ((spare_eq_spare large).1 same)) _
  rcases σ with m | ⟨⟨m, β⟩ | ⟨π', a, _⟩ | ⟨β, a, _⟩, i⟩ <;> cases h
  · exact ⟨aim_congr fun γ hγ => met γ (by simpa [Placement.request, Placement.requestAt, Placement.position] using hγ),
      m.1.asks.2.1, input_eq_zero large _ (large.column_spare ..)⟩
  · refine ⟨aim_congr fun γ hγ => (met γ ?_).trans ((ite_eq_left hγ).trans ?_), ?_⟩
    · rcases hγ with hγ | hγ <;> simp [Placement.request, hγ]
    · simp only [Placement.detour, base, Test.place, Placement.position]
      split
      · rfl
      · simp only [add_assoc, add_comm, add_left_comm]
    · simp only [base]
      split
      · exact ⟨rfl, rfl⟩
      · rw [Pi.add_apply, Pi.add_apply, m.1.asks.2.1, input_eq_zero large m.1 (large.column_spare ..), zero_add, zero_add]
        exact ⟨empty (fun h => ne h.1.symm) _, empty (fun h => absurd h.2 (by decide)) _⟩
  · refine ⟨aim_congr fun γ hγ => met γ (by simpa [Placement.request, Placement.requestAt] using hγ),
      empty (fun h => absurd h.2 ?_) _, empty (fun h => ne h.1) _⟩
    split <;> decide

/-- The questions of the test τ that select the line v. -/
def onLine (L : Lists C R) (key : C.Key R) (j : ℕ) (τ : Test D (seedLength R D u)) (v : C.K) : Finset (L.Question j) :=
  univ.filter fun e => e.test = τ ∧ τ.line key j e.input = v

/-- At its own position, the mask of a negative question meets neither companions nor references. -/
theorem twin_of_same_position (served : P.Served key pools) {e : L.Question j} (negative : ¬e.Positive key)
    {c : Copy R D u j} {σ : L.Slot j} (other : σ ≠ .inl (e, c)) (position : owner P.1 σ = some (P.position (e, c)))
    (meets : aim e.test key j (key.state j (P.selected key pools σ)) =
      aim e.test key j (e.test.place j (P.2 (P.position (e, c))) e.input)) :
    ∃ e' ∈ onLine L key j e.test (e.test.line key j e.input), e' ≠ e ∧ P.1 (e', c) = P.1 (e, c) := by
  obtain ⟨entry, first, second⟩ := aim_selected large served position
  have same : aim e.test key j (base key σ) = aim e.test key j e.input :=
    add_right_cancel (((aim_place large first second _).symm.trans (entry.symm.trans meets)).trans
      (aim_place large e.asks.2.1 (input_eq_zero large e (large.column_spare ..)) _))
  have line := congrFun same e.test.half
  rcases σ with ⟨e', c'⟩ | ⟨⟨m, β⟩ | ⟨π, a, listed⟩ | ⟨β, a, _⟩, i⟩
  · simp only [owner, Placement.position, Option.some.injEq, Prod.mk.injEq] at position
    obtain ⟨test, rfl, choice⟩ := position
    exact ⟨e', mem_filter.2 ⟨mem_univ _, test, line⟩, fun h => other (by rw [h]), choice⟩
  · have test : m.1.test = e.test := congrArg Prod.fst (Option.some.inj position)
    exfalso
    by_cases h : β (m.1.test.half + 1) = m.1.test.partner
    · -- This companion is on the line of the reference 0.
      rw [base, ite_eq_left h] at line
      exact negative ⟨0, L.zero_mem_references _, by rwa [Pi.single_zero]⟩
    · -- This one is elsewhere in its line.
      have blank (e : L.Question j) : aim e.test key j e.input (e.test.half + 1) = 0 :=
        (C.round_congr (x' := 0) fun γ hγ => input_eq_zero large e (hγ.trans (Cell.fedBy_other ..))).trans (by simp)
      have := congrFun same (e.test.half + 1)
      rw [blank, ← test, base, ite_eq_right h, aim_add_single (input_eq_zero large _ (large.column_spare ..)), Pi.add_apply,
        blank, zero_add, aim, C.round_single, ite_eq_left (by rw [large.column_spare, Test.target, Cell.fedBy_other]),
        Design.Key.oneSided, Equiv.apply_symm_apply, ite_eq_right (other_half_ne _), mul_one] at this
      exact (C.suitable _ _ _).entry_ne_zero _ _ this
  · cases position
    exact (negative ⟨a, listed, line⟩).elim
  · cases position

end ManyRounds.Freshness
