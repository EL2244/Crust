import Vrf.Math.Database.Witness.Controls
import Quantum.Covers
/-! # Steps, costs and loads against quantum adversaries -/
noncomputable section
namespace Vrf.Database.Witness
open Classical Common Quantum Quantum.Textbook
variable {X Y : Type}

/-- The toss is the shadow of a quantum adversary with no query. Each of the five bounds gives 1/2 for it, at one step of
chance 1/2 or at the cost 1/2, and no smaller value holds. -/
def Stepped : Prop := ∃ A : Attacker Unit (Call Unit Unit) (Call.Reply Unit Bool) Unit,
  A.Caps (fun _ => false) 1 0 0 0 ∧ A.shadow () = toss ∧
  let R e := Resists (fun _ => false) (A.shadow ()) 0 1 0 1 1 0 0 (1 / 2) e 0
  let P e := Pays (fun _ => false) (A.shadow ()) 0 0 1 1 0 0 (1 / 2) e 0
  (Counted → R (1 / 2)) ∧ (Quantum → R (1 / 2)) ∧ (Sharp → R (1 / 2)) ∧ (CountedPays → P (1 / 2)) ∧ (QuantumPays → P (1 / 2)) ∧
  ∀ e < 1 / 2, ¬ R e ∧ ¬ P e
/-- Search as a load: nothing wins, and a list is heavy once it holds a marked entry. -/
def marks (T : X → Set Y) : Game X Y Empty Unit Unit Unit := ⟨.pure (), fun _ _ => .pure (), fun _ _ _ => (),
  fun _ _ => False, fun _ _ D => if ∃ a ∈ D, a.2 ∈ T a.1 then 1 else 0, 1⟩
/-- The chance of a heavy record is that of search. Both halves of each quantum bound give κ (q + h + 1)² ε for it, with 10
or 4 for κ. -/
def Loaded : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (T : X → Set Y) (ε : ℝ), 0 ≤ ε → (∀ x, pr (unif Y) (· ∈ T x) ≤ ε) →
  (∀ N, (marks T).Ok N 0 ε 0) ∧
  (∀ p, chance (marks T) (fun _ => (fun _ => ()) <$> (hands one).run (framed fun _ => p)) (marks T).Heavy = search T p) ∧
  ∀ (A : Alg Unit X Y X) q d h, Queries A q d h → let N := q + h + 1
    let R (κ : ℝ) := Resists (Frame.mark fun _ => true) (A.framed.shadow ()) 1 0 N 0 1 ε 0 0 (κ * N ^ 2 * ε) 0 ∧
      ∃ e, Resists (Frame.mark fun _ => true) (A.framed.shadow ()) 1 0 N 1 1 0 ε 0 e (κ * N ^ 2 * ε)
    (Quantum → R 10) ∧ (Sharp → R 4) ∧ ∀ κ, R κ → search T (A.shadow ()) ≤ κ * N ^ 2 * ε
/-- One quantum query and one look make a list heavy with chance 17/32 at η = 1/4, above the classical value N η = 1/2. -/
def Overloaded : Prop := ∃ A : Attacker Unit (Frame (Fin 4) (Fin 4)) (Frame.Reply (fun _ => Fin 4) Unit) Bool,
  A.Caps (Frame.mark fun _ => true) 1 1 1 0 ∧ ∀ e, ¬ Resists (Frame.mark fun _ => true) (A.shadow ()) 1 0 2 1 1 0 (1 / 4) 0 e (2 * (1 / 4))
/-- The quantum bounds cover each classical program, at all counts. The classical bound gives (n + 1) ε for search as a load. -/
def Covered : Prop := (∀ (Q α : Type) (R : Q → Type) o (p : Prog Q R α) (q n m J top : ℕ) (δ η ε : ℝ),
    Law.Calls o p q → 0 ≤ δ → 0 ≤ η → 0 ≤ ε → 0 < top → let N := q + n
    let b (κ : ℝ) := √J * (N.choose top * √(κ * η) ^ top)
    let S (κ : ℝ) := Resists o p n m N J top δ η ε ((N * (√(κ * δ) + b κ) + √(m * ε)) ^ 2) (b κ ^ 2)
    (Quantum → S 10) ∧ (Sharp → S 4)) ∧
  ∀ (X Y : Type) (p : Program X Y X) (n : ℕ) (ε : ℝ), Calls p n → 0 ≤ ε → Counted →
    ∃ e, Resists (Frame.mark fun _ => true) (framed fun _ : Unit => p) 1 0 (n + 1) 1 1 0 ε 0 e ((n + 1) * ε)

theorem stepped : Stepped := by
  have c : Law.Calls (fun _ => false) toss 0 := ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨A, e, hA⟩ := covers Unit _ Unit _ (fun _ => false) (fun _ => toss) 1 0 fun _ => c
  obtain ⟨ok, val, -, paid, cost, -⟩ := lateNeeded
  have c' : Law.Calls (fun c : Call Unit Unit => !c matches .step _) toss 0 := ⟨le_rfl, fun _ => trivial⟩
  have run := (through_ok (a := fun _ => true) c').1
  refine ⟨A, hA, by rw [e], fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun x hx => ⟨fun r => ?_, fun r => ?_⟩⟩
  · simpa [e] using h _ _ _ _ toss 0 0 1 1 1 0 0 (1 / 2) c le_rfl le_rfl (by norm_num) one_pos
  · simpa using h _ _ _ A _ 0 0 0 0 1 1 1 0 0 (1 / 2) hA le_rfl le_rfl (by norm_num) one_pos
  · simpa using h _ _ _ A _ 0 0 0 0 1 1 1 0 0 (1 / 2) hA le_rfl le_rfl (by norm_num)
  · simpa [e] using h _ _ _ _ toss 0 0 1 1 0 0 (1 / 2) c le_rfl le_rfl (by norm_num)
  · simpa using h _ _ _ A _ 0 0 0 0 1 1 4 0 0 (1 / 2) hA le_rfl le_rfl le_rfl (by norm_num)
  all_goals simp only [e] at r
  · have := (r _ _ _ _ _ _ (coin false) (fun _ => through _) (ok _) (by simp) rfl fun _ => ⟨(through_ok c').2, by
      rw [run]; exact ⟨le_rfl, fun _ => trivial⟩⟩).1
    rw [run, val] at this
    linarith
  · have := (r _ _ _ _ _ _ (coin false) (fun _ => through _) _ (paid _) (by simp) rfl (fun _ => (through_ok c').2)
      (by rw [run]; exact cost.le)).1
    rw [run, val] at this
    linarith
variable [Fintype Y] [Nonempty Y] {T : X → Set Y}
theorem marks_ok {ε} (hT : ∀ x, pr (unif Y) (· ∈ T x) ≤ ε) (N) : (marks T).Ok N 0 ε 0 := by
  refine ⟨fun _ _ => by simp [marks], fun _ D D' _ l => ⟨id, fun _ => ?_⟩, fun _ D x _ _ _ => by simp [marks, pr],
    fun _ D x _ _ => ⟨fun y => ?_, (pr_mono _ fun y h => ?_).trans (hT x)⟩, fun _ _ => nofun⟩
  · simp only [marks]; split_ifs with a b
    exacts [le_rfl, (b (a.imp fun _ h => ⟨l h.1, h.2⟩)).elim, zero_le_one, le_rfl]
  · simp only [marks]; split_ifs <;> omega
  · simp only [marks] at h
    split_ifs at h with a b b
    any_goals omega
    obtain ⟨z, c, m⟩ := b
    rcases Finset.mem_insert.1 c with rfl | c
    exacts [m, (a ⟨z, c, m⟩).elim]
theorem marks_heavy (p : Program X Y X) :
    chance (marks T) (fun _ => (fun _ => ()) <$> (hands one).run (framed fun _ => p)) (marks T).Heavy = search T p := by
  have a : answer (marks T) = answer (needle T) := funext fun c => by cases c <;> rfl
  have b : (marks T).Heavy = (needle T).wins := by
    funext s D; simp only [Game.Heavy, marks, needle, plain, exists_const]; split_ifs with h <;> simp [h]
  rw [← (pinned X Y 0).2.2.1, chance, a, b]; rfl
theorem heavy_le {ε e e' N} (hT : ∀ x, pr (unif Y) (· ∈ T x) ≤ ε) {p : Program X Y X}
    (r : Resists (Frame.mark fun _ => true) (framed fun _ : Unit => p) 1 0 N 1 1 0 ε 0 e e') : search T p ≤ e' :=
  marks_heavy p ▸ (r _ _ _ _ _ _ (marks T) (fun _ => hands one) (marks_ok hT _) (by simp) rfl
    fun _ => hands_fits (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩).2
theorem recast {Q α : Type} {R : Q → Type} {o} {p : Prog Q R α} {n m N J top δ η ε e e' a b}
    (r : Resists o p n m N J top δ η ε e e') (h : e = a) (h' : e' = b) : Resists o p n m N J top δ η ε a b := h ▸ h' ▸ r
theorem loaded : Loaded := by
  intro X Y _ _ T ε hε hT
  refine ⟨marks_ok hT, marks_heavy, fun A q d h c => have f := (framed_caps c).1; ⟨fun k =>
    ⟨recast (k _ _ _ A.framed _ q d h 1 0 0 1 ε 0 0 f hε le_rfl le_rfl one_pos) ?_ (by simp),
      _, recast (k _ _ _ A.framed _ q d h 1 0 1 1 0 ε 0 f le_rfl hε le_rfl one_pos) rfl ?_⟩, fun k =>
    ⟨recast (k _ _ _ A.framed _ q d h 1 0 0 1 ε 0 0 f hε le_rfl le_rfl) ?_ (by simp),
      _, recast (k _ _ _ A.framed _ q d h 1 0 1 1 0 ε 0 f le_rfl hε le_rfl) rfl ?_⟩,
    fun κ ⟨_, _, r⟩ => heavy_le hT ((framed_caps c).2 ▸ r)⟩⟩
  all_goals
    simp only [Nat.cast_zero, Nat.cast_one, Real.sqrt_zero, Real.sqrt_one, zero_mul, one_mul, add_zero, mul_pow, pow_one, Nat.choose_one_right]
    rw [Real.sq_sqrt (by positivity)]; ring
theorem overloaded : Overloaded := by
  obtain ⟨c, share, value, -⟩ := Textbook.Witness.grover_holds
  refine ⟨Textbook.Witness.grover.framed, (framed_caps c).1, fun e r => ?_⟩
  have := heavy_le (T := fun _ => {0}) (fun _ => share) ((framed_caps c).2 ▸ r)
  rw [value] at this
  norm_num at this
theorem covered : Covered := by
  refine ⟨fun Q α R o p q n m J top δ η ε c hδ hη hε ht => ?_, fun X Y p n ε c hε k =>
    ⟨_, recast (k _ _ _ _ _ n 1 0 1 1 0 ε 0 (framed_calls c) le_rfl hε le_rfl one_pos) rfl (by simp)⟩⟩
  obtain ⟨A, e, hA⟩ := covers Unit _ α _ o (fun _ => p) 1 q fun _ => c
  exact ⟨fun k => by simpa only [e, zero_add] using k _ _ _ A o 0 0 q n m J top δ η ε hA hδ hη hε ht,
    fun k => by simpa only [e, zero_add] using k _ _ _ A o 0 0 q n m J top δ η ε hA hδ hη hε⟩
theorem met : Stepped ∧ Loaded ∧ Overloaded ∧ Covered := ⟨stepped, loaded, overloaded, covered⟩
end Vrf.Database.Witness
