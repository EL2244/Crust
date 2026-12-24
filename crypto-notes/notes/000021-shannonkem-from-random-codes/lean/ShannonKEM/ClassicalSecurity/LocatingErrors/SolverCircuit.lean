import ShannonKEM.ClassicalSecurity.LocatingErrors.Potential
import ShannonKEM.Background.Circuits.BinaryComparison
import ShannonKEM.ClassicalSecurity.LocatingErrors.LinearSystem
/-!
# The search as a circuit

The circuit does not store the coins of the stack. It keeps the height, and for each column the height at
which it enters the stack, as numbers of `L` bits. A run pops, resamples the columns on the stack, calls
the test, and pushes if the test accepts. The final linear system follows the last run.

`Val test T c W y r` says that a circuit of cost `c`, which starts from the wires `W` and pays `T` for
each call of `test`, outputs `y` with probability at least `r`. Each lemma `val_…` puts one part of a run
in front of a circuit `next` for the rest.
-/
noncomputable section
namespace ShannonKEM.Search
open Classical Sum
variable {B Ω X Y κ κ' μ ρ Ξ : Type} {t G T L h l : ℕ} {test : Ω → (B → Bit) → Prop} {W : Wires X}
  {heads : Ξ → Prop}

/-! ## Numbers on wires -/

section
variable {a b : X → ℕ}

theorem constant_number (c : ℕ) : Num L W fun _ => c := fun i => .const (bit (c.testBit i = true))

theorem cost_select_number {p : X → Prop} [∀ x, Decidable (p x)] (hp : Has W fun x => bit (p x))
    (ha : Num L W a) (hb : Num L W b) :
    Cost (L * 3) W (vec (bnum L fun x => if p x then a x else b x)) := by
  refine (Cost.vec fun i => (C1.mux (n := 0) (m := 0) (· = 1) hp (ha i).c1 (hb i).c1).congr
    fun x => ?_).le (by rw [Nat.card_fin])
  by_cases holds : p x <;> simp only [bit_one, bnum, holds, ite_true, ite_false]

theorem cost_less_than (ha : Num L W a) (hb : Num L W b) (small : ∀ x, a x < 2 ^ L ∧ b x < 2 ^ L) :
    B1 (L * 4) W fun x => a x < b x :=
  (ltv L a b (fun _ => False) W ha hb small (.const _)).congr fun _ => or_iff_left And.right

theorem cost_add_constant (c : ℕ) (ha : Num L W a) : Cost (L * 2) W (vec (bnum L fun x => a x + c)) := by
  simpa only [ite_false, Nat.add_zero] using addc L c a (fun _ => False) W ha (.const _)

/-- A comparison, an addition and a selection. -/
theorem cost_select_by_order {a' d : X → ℕ} (c : ℕ) (ha : Num L W a) (hb : Num L W b)
    (small : ∀ x, a x < 2 ^ L ∧ b x < 2 ^ L) (ha' : Num L W a') (hd : Num L W d) :
    Cost (L * 9) W (vec (bnum L fun x => if a x < b x then a' x else d x + c)) :=
  ((Cost.both (cost_less_than ha hb small) (cost_add_constant c hd)).bind fun _ old new =>
    cost_select_number (p := fun x => a x < b x) (new _ (.inl rfl)) (fun i => old (ha' i))
      fun i => new _ (.inr ⟨i, rfl⟩)).le (by omega)

/-- Truncated subtraction adds `2 ^ L - D`, unless the result is 0. -/
theorem cost_sub_constant (D : ℕ) (ha : Num L W a) (small : ∀ x, a x < 2 ^ L ∧ D < 2 ^ L) :
    Cost (L * 9) W (vec (bnum L fun x => a x - D)) := by
  refine (cost_select_by_order (2 ^ L - D) ha (constant_number D) small (constant_number 0) ha).out
    fun g ⟨i, digit⟩ => .inl ⟨i, digit.trans (funext fun x => ?_)⟩
  have := small x
  simp only [bnum]
  split
  · rw [show a x - D = 0 by omega]
  · rw [show a x + (2 ^ L - D) = 2 ^ L + (a x - D) by omega, Nat.testBit_two_pow_add_gt i.2]

end

/-! ## The state on wires -/

/-- The first coin that shows heads is the one for the height `f`. If there is none, `f` exceeds `h`. -/
def EntersAt (heads : Ξ → Prop) (f : ℕ) (s : ColumnCoins h Ξ) : Prop :=
  ∀ j, OnStack heads s j ↔ f < j ∧ f < h + 1

theorem exists_entersAt (heads : Ξ → Prop) (s : ColumnCoins h Ξ) : ∃ f ≤ h + 1, EntersAt heads f s := by
  obtain ⟨f, small, least⟩ :=
    first (fun j => OnStack heads s (j + 1)) h fun j _ on => on.mono (Nat.le_succ _)
  refine ⟨f, small, fun j => ⟨fun ⟨i, below, coin⟩ => ?_, fun below => ?_⟩⟩
  · have := (least i (by omega)).2 ⟨i, Nat.lt_succ_self _, coin⟩
    omega
  · exact ((least f (by omega)).1 le_rfl).mono below.1

theorem EntersAt.redraw {f f' : ℕ} {s z : ColumnCoins h Ξ} (old : EntersAt heads f s)
    (new : EntersAt heads f' z) : EntersAt heads (if f < l then f else l + f') (redrawAbove l s z) := by
  intro j
  rw [onStack_redrawAbove, old, new]
  split <;> omega

/-- The wires hold the height of the state `a`, and the heights `entry` at which its columns enter. -/
structure HoldsStack (heads : Ξ → Prop) (L : ℕ) (W : Wires X) (a : X → StackState κ h Ξ)
    (entry : X → κ → ℕ) : Prop where
  height : Num L W fun x => (a x).1
  entries : ∀ c, Num L W fun x => entry x c
  enters : ∀ x c, EntersAt heads (entry x c) ((a x).2 c)
  small : ∀ x c, entry x c < 2 ^ L

variable {a : X → StackState κ h Ξ} {entry : X → κ → ℕ} {c : ℕ} {y : X → κ' → Bit} {r : ℚ}

/-- This stays true with more wires, and with more coins in the probability space. -/
theorem HoldsStack.later {V : Wires Y} (holds : HoldsStack heads L W a entry) (f : Y → X)
    (old : ∀ {g}, Has W g → Has V fun z => g (f z)) :
    HoldsStack heads L V (fun z => a (f z)) fun z => entry (f z) :=
  ⟨fun i => old (holds.height i), fun c i => old (holds.entries c i), fun z => holds.enters (f z),
    fun z => holds.small (f z)⟩

/-- The gates that decide for each of `n` columns whether it is on the stack. -/
def stackedCost (n L : ℕ) : ℕ := n * (L * 4 + L * 4 + 1)

/-- The gates of one run apart from the trial, for `n` columns and `r` rows. -/
def upkeepCost (n r L : ℕ) : ℕ := L * 14 + n * (L * 9) + stackedCost n L + r * (n + 1)

variable [Fintype κ] [Fintype μ] [Fintype ρ]

theorem HoldsStack.cost_stacked (holds : HoldsStack heads L W a entry)
    (room : ∀ x, (a x).1 + (h + 1) < 2 ^ L) :
    Cost (stackedCost (Nat.card κ) L) W (vec fun x c => bit (Stacked heads (a x) c)) := by
  refine Cost.vec fun c => ?_
  have belowHeight := cost_less_than (holds.entries c) holds.height
    fun x => ⟨holds.small x c, by have := room x; omega⟩
  have belowTop := cost_less_than (holds.entries c) (constant_number (h + 1))
    fun x => ⟨holds.small x c, by have := room x; omega⟩
  exact (B1.op And belowHeight belowTop).congr fun x => (holds.enters x c _).symm

/-! ## The parts of a run -/

/-- Pop, with the new coins `Z` built in. -/
theorem val_pop {D : ℕ} (holds : HoldsStack heads L W a entry) (hD : D < 2 ^ L)
    (room : ∀ x, (a x).1 + (h + 1) < 2 ^ L) (Z : κ → ColumnCoins h Ξ)
    (next : ∀ V entry', (∀ {g}, Has W g → Has V g) →
      HoldsStack heads L V (fun x => popStack D (a x) Z) entry' → Val test T c V y r) :
    Val test T (L * 9 + (Nat.card κ * (L * 9) + c)) W y r := by
  choose new low enters using fun c => exists_entersAt heads (Z c)
  refine Val.gates (cost_sub_constant D holds.height fun x => ⟨by have := room x; omega, hD⟩)
    fun V₁ old₁ lowered => ?_
  have redrawn (c : κ) := cost_select_by_order (new c) (fun i => old₁ (holds.entries c i)) (hasV lowered)
    (fun x => ⟨holds.small x c, by have := room x; omega⟩) (fun i => old₁ (holds.entries c i))
    (hasV lowered)
  refine Val.gates (Cost.all _ redrawn) fun V₂ old₂ entries => ?_
  exact next V₂ (fun x c => if entry x c < (a x).1 - D then entry x c else (a x).1 - D + new c)
    (fun on => old₂ (old₁ on))
    { height := fun i => old₂ (hasV lowered i)
      entries := fun c i => entries _ ⟨c, i, rfl⟩
      enters := fun x c => (holds.enters x c).redraw (enters c)
      small := fun x c => by have := room x; have := low c; split <;> omega }

/-- Push, if the test has accepted. -/
theorem val_push (K : ℕ) {accepted : X → Prop} (holds : HoldsStack heads L W a entry)
    (outcome : Has W fun x => bit (accepted x))
    (next : ∀ V, (∀ {g}, Has W g → Has V g) →
      HoldsStack heads L V (fun x => (if accepted x then (a x).1 + K else (a x).1, (a x).2)) entry →
      Val test T c V y r) :
    Val test T (L * 2 + (L * 3 + c)) W y r := by
  refine Val.gates (cost_add_constant K holds.height) fun V₁ old₁ raised => ?_
  refine Val.gates (cost_select_number (b := fun x => (a x).1) (old₁ outcome) (hasV raised)
    fun i => old₁ (holds.height i)) fun V₂ old₂ selected => ?_
  exact next V₂ (fun on => old₂ (old₁ on))
    ⟨hasV selected, fun c i => old₂ (old₁ (holds.entries c i)), holds.enters, holds.small⟩

variable {inst : X → Instance ρ μ t} (σ : κ ↪ μ)

/-- Solve the final linear system. -/
theorem val_readout (given : HasM W fun x => view (inst x).2.1 id (inst x).1)
    (holds : HoldsStack heads L W a entry) (room : ∀ x, (a x).1 + (h + 1) < 2 ^ L) :
    Val test T (stackedCost (Nat.card κ) L + readoutCost (Nat.card κ) (Nat.card ρ) (Nat.card μ)) W
      (fun x => (inst x).2.1)
      (Pr fun x => readErrors (inst x) σ (Stacked heads (a x)) = (inst x).2.1) := by
  refine Val.gates (holds.cost_stacked room) fun V₁ old stacked => ?_
  have system := Cost.ent (W := V₁) (n := 1)
    (M := fun x => finalSystem (inst x) σ (Stacked heads (a x))) fun
    | none, inl i => (old (given i none)).c1
    | none, inr _ => (Has.const 0).c1
    | some j, i => (hasV stacked j).op (fun u v => (1 + u) * v) (old (has_cols given σ (j, i)))
  refine Val.le (Val.gates system fun V₂ _ built =>
    Val.gates (c := 0) (slv.cost slv_cost some (hasM built) (elements κ)) fun V₃ _ solved => ?_) ?_ le_rfl
  · exact Val.out (o := fun x => readErrors (inst x) σ (Stacked heads (a x)))
      fun l => solved _ ⟨none, inr l, rfl⟩
  · simp only [length_elements, Finite.card_option, Nat.card_sum, readoutCost, Nat.mul_one]
    exact le_rfl

variable [Fintype Ω] [Nonempty Ω] {g : Augmented ρ κ → ℚ} (hg : Distinguisher test G g)
include hg

/-- Run the distinguisher on the matrix `M`. Going on with an outcome is worth `worth x outcome`. -/
theorem val_distinguisher [Finite X] [Nonempty X] {M : X → Augmented ρ κ} (hM : HasM W M)
    (worth : X → Prop → ℚ)
    (next : ∀ (V : Wires (X × Ω)) (accepted : X × Ω → Prop), (∀ {g}, Has W g → Has V fun z => g z.1) →
      Has V (fun z => bit (accepted z)) →
      Val test T c V (fun z => y z.1) (avg fun z => worth z.1 (accepted z))) :
    Val test T (G + (T + c)) W y
      (avg fun x => g (M x) * worth x True + (1 - g (M x)) * worth x False) := by
  obtain ⟨Θ, _, _, prepare, cheap, accepts⟩ := hg
  have input (θ) : Cost G W (vec fun x => prepare θ (M x)) := (cheap θ).pull M
    (fun _ ⟨i, j, same⟩ => same ▸ hM i j) fun _ ⟨i, same⟩ => ⟨_, ⟨i, rfl⟩, same⟩
  refine (Val.coin fun θ => Val.gates (input θ) fun V old prepared => Val.call (hasV prepared)
    (next _ (fun z => test z.2 (prepare θ (M z.1))) (fun on => (old on).lift _ _)
      (.inl (.inr rfl)))).le le_rfl (le_of_eq ?_)
  have outcomes (x) (P : Prop) : worth x P = if P then worth x True else worth x False := by
    by_cases holds : P <;> simp [holds]
  simp only [avg_prod]
  rw [avg_comm]
  refine avg_congr fun x => ?_
  rw [avg_congr fun θ => (avg_congr fun ω => outcomes x (test ω (prepare θ (M x)))).trans (avg_ite ..),
    accepts]
  simp only [avg_add, avg_mul', avg_sub, avg_const]

/-- Resample the columns on the stack, and run the distinguisher. -/
theorem val_trial [Finite X] [Nonempty X] (given : HasM W fun x => view (inst x).2.1 id (inst x).1)
    (holds : HoldsStack heads L W a entry) (room : ∀ x, (a x).1 + (h + 1) < 2 ^ L)
    (worth : X → Prop → ℚ)
    (next : ∀ (V : Wires (X × Ω)) (accepted : X × Ω → Prop), (∀ {g}, Has W g → Has V fun z => g z.1) →
      Has V (fun z => bit (accepted z)) →
      Val test T c V (fun z => y z.1) (avg fun z => worth z.1 (accepted z))) :
    Val test T (stackedCost (Nat.card κ) L + (Nat.card ρ * (Nat.card κ + 1) + (G + (T + c)))) W y
      (avg fun x => trialRate g (inst x) σ (Stacked heads (a x)) * worth x True +
        (1 - trialRate g (inst x) σ (Stacked heads (a x))) * worth x False) := by
  refine Val.gates (holds.cost_stacked room) fun V₁ old₁ stacked => ?_
  have resample (new : Table ρ κ) := Cost.ent (W := V₁) (n := 1)
    (M := fun x => view (inst x).2.pad.1 (hole σ (Stacked heads (a x))).1 (join (inst x).1 new)) fun
    | i, none => (old₁ (has_view given (has_cols given σ) (fun _ => False) new i none)).c1
    | i, some j =>
      ((hasV stacked j).op (fun u v => if u = 1 then new i j else v)
        (old₁ (given i (some (σ.1 j))))).congr fun x => by
          simp only [bit_one, view, Option.elim, hole]
          split <;> rfl
  refine (Val.coin fun new => Val.gates (resample new) fun V₂ old₂ resampled =>
    val_distinguisher hg (hasM resampled) worth fun V accepted old =>
      next V accepted fun on => old (old₂ (old₁ on))).le ?_ (le_of_eq ?_)
  · rw [Finite.card_option, Nat.mul_one]
  · rw [avg_comm]
    refine avg_congr fun x => ?_
    simp only [avg_add, avg_mul', avg_sub, avg_const]
    rfl

/-- **The circuit for `n` runs** finds the errors as often as the search does. -/
theorem val_search [Finite Ξ] [Nonempty Ξ] (K D : ℕ) (hD : D < 2 ^ L) (n : ℕ) [Finite X] [Nonempty X]
    (given : HasM W fun x => view (inst x).2.1 id (inst x).1) (holds : HoldsStack heads L W a entry)
    (room : ∀ x, (a x).1 + n * K + (h + 1) < 2 ^ L) :
    Val test T (n * (G + T + upkeepCost (Nat.card κ) (Nat.card ρ) L) +
        (stackedCost (Nat.card κ) L + readoutCost (Nat.card κ) (Nat.card ρ) (Nat.card μ)))
      W (fun x => (inst x).2.1)
      (avg fun x => meanAfterRuns (popStack D) (pushStack K)
        (fun b => trialRate g (inst x) σ (Stacked heads b))
        (fun b => ind (readErrors (inst x) σ (Stacked heads b) = (inst x).2.1)) n (a x)) := by
  induction n generalizing X with
  | zero => exact (val_readout σ given holds fun x => by have := room x; omega).le (by omega) le_rfl
  | succ n ih =>
    simp only [Nat.succ_mul] at room
    simp only [meanAfterRuns]
    rw [avg_comm]
    refine Val.coin fun Z => ?_
    have room' (x) : (popStack D (a x) Z).1 + K + n * K + (h + 1) < 2 ^ L := by
      have := room x
      simp only [popStack]
      omega
    let worth (x) (accepted : Prop) := meanAfterRuns (popStack D) (pushStack K)
      (fun b => trialRate g (inst x) σ (Stacked heads b))
      (fun b => ind (readErrors (inst x) σ (Stacked heads b) = (inst x).2.1)) n
      (if accepted then (popStack D (a x) Z).1 + K else (popStack D (a x) Z).1, (popStack D (a x) Z).2)
    -- Pop, make a trial, push, and go on.
    refine Val.le
      (val_pop holds hD (fun x => by have := room x; omega) Z fun V₁ _ old₁ popped =>
        val_trial σ hg (inst := inst) (fun i o => old₁ (given i o)) popped
          (fun x => by have := room' x; omega) worth fun V₂ accepted old₂ outcome =>
        val_push K (popped.later Prod.fst old₂) outcome fun V₃ old₃ pushed =>
        ih (inst := fun z : X × Ω => inst z.1) (fun i o => old₃ (old₂ (old₁ (given i o)))) pushed
          fun z => by have := room' z.1; dsimp only; split <;> omega) ?_ (le_of_eq ?_)
    · rw [Nat.succ_mul]
      unfold upkeepCost
      omega
    · simp only [worth, ite_true, ite_false]
      rfl

end ShannonKEM.Search
