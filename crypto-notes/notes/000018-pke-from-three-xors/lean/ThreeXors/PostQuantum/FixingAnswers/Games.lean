import ThreeXors.PostQuantum.FixingAnswers.Distinguishers
import ThreeXors.PostQuantum.FixingAnswers.LazySampling

/-! # The table of answers does not help in games

A circuit with gates from the table is a program. By lazy sampling and presampling, each program is very unlikely to do
better than a quantum circuit, and there are few programs. So almost surely none does better, even if it is chosen after
the table. This is a form of Proposition 30.10(a). -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum
variable {Q : Set QGate} {advice : Advice} {s : ℕ}

/-! ## The part of the table that circuits of cost s can read -/

/-- The names of the gates that read at most s bits. -/
abbrev SmallName (s : ℕ) : Type := Σ w : Fin (s + 1), SamplerPair w.1 × Fin (copies w.1)

/-- The entries of the table for these gates. There are finitely many. -/
abbrev SmallEntry (s : ℕ) : Type := Query fun ν : SmallName s => ν.1.1

/-- The same entry in the whole table. -/
def SmallEntry.toEntry (q : SmallEntry s) : Entry := ⟨⟨q.1.1.1, q.1.2⟩, q.2⟩

theorem toEntry_injective : Function.Injective (SmallEntry.toEntry (s := s)) := by
  rintro ⟨⟨⟨w, _⟩, label⟩, y⟩ ⟨⟨⟨w', _⟩, label'⟩, y'⟩ same
  cases same
  rfl

/-- Such a name is written in O(s³) bits. -/
theorem few_smallNames (pos : 0 < s) : Few (SmallName s) (327 * s ^ 3) := by
  have labels (w : Fin (s + 1)) : Few (SamplerPair w.1 × Fin (copies w.1)) (44 * s ^ 2 + 6 * s * (47 * s ^ 2)) := by
    have le : w.1 ≤ s := w.is_le
    refine ((few_tasks w.1).prod (.of_card_le ((Nat.card_fin _).trans_le (Nat.le_succ _)))).mono ?_
    unfold copies
    gcongr
  refine ((Few.of_card_le (Nat.card_fin (s + 1)).le).sigma labels).mono ?_
  linarith [Nat.le_self_pow three_ne_zero s, Nat.pow_le_pow_right pos (show 2 ≤ 3 by omega)]

/-- A circuit of cost s uses only these gates. -/
theorem tabulates_gatesOf (τ : Entry → F2) (s : ℕ) : Tabulates (fun q : SmallEntry s => τ q.toEntry) (gatesOf τ) s := by
  rintro w k _ ⟨pos, -, label, rfl⟩ cost
  exact ⟨by omega, ⟨⟨k, by omega⟩, label⟩, fun y => y, IsProj.id, fun _ => rfl⟩

/-! ## One game -/

/-- The quantum circuit that simulates a program by lazy sampling has size at most (s + 1)^26, with enough fixed entries
for a union bound over 2^(400 s⁴) events. -/
theorem simulation_size (pos : 0 < s) :
    (s * (400 * s ^ 4) * s + s) * (2 * s + 3) + 3 * s ≤ 2008 * s ^ 7 ∧
    (s + 1) * (33 * (2008 * s ^ 7)) ≤ (s + 1) ^ 26 := by
  have power {i : ℕ} (le : i ≤ 7) : s ^ i ≤ s ^ 7 := Nat.pow_le_pow_right pos le
  constructor
  · linarith [power (i := 1) (by omega), power (i := 2) (by omega), power (i := 6) (by omega)]
  · have constant : 33 * 2008 ≤ (s + 1) ^ 18 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ s + 1 by omega) 18)
    calc (s + 1) * (33 * (2008 * s ^ 7)) = (s + 1) * (33 * 2008 * s ^ 7) := by rw [Nat.mul_assoc 33]
      _ ≤ (s + 1) * ((s + 1) ^ 18 * (s + 1) ^ 7) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul constant (Nat.pow_le_pow_left s.le_succ 7))
      _ = (s + 1) ^ 26 := by rw [← pow_add, ← pow_succ']

/-- If quantum circuits win with probability at most β, then for almost all tables no circuit of cost s wins with
probability above β + 1/s. This is Lemma 30.9 with a union bound over all programs. -/
theorem likely_hardWith (hQ : toffoliHadamard ⊆ Q) {X Y : Type} [Bits X] [Bits Y] [AddCommGroup Y] [LinearBits Y]
    (pos : 0 < s) (hX : len X ≤ s) (hY : len Y ≤ s) {game : Law (X × Set Y)} {β : ℝ} (le_one : β ≤ 1)
    (hard : QHard Q advice game ((s + 1) ^ 26) β) :
    Likely (answers Q advice) (1 / 2 ^ (6 * s ^ 4)) fun τ => HardWith (gatesOf τ) game s (β + 1 / s) := by
  have names := few_smallNames pos
  have := names.finite
  have : Nonempty (SmallName s) :=
    let same : SmallMap (Str 1) (Str 1) 1 := ⟨fun y => y, IsProj.id.hasCirc⟩
    ⟨⟨⟨1, by omega⟩, (same, same), ⟨0, by simp [copies]⟩⟩⟩
  have narrow (ν : SmallName s) : ν.1.1 ≤ s := ν.1.is_le
  -- There are 2^O(s⁴) programs.
  have programs : Few (Program (fun ν : SmallName s => ν.1.1) X Y s) (394 * s ^ 4) := by
    have power {i : ℕ} (le : i ≤ 4) : s ^ i ≤ s ^ 4 := Nat.pow_le_pow_right pos le
    refine (few_programs names narrow pos hX hY).mono ?_
    linarith [power (i := 1) (by omega), power (i := 2) (by omega), power (i := 3) (by omega)]
  obtain ⟨room, large⟩ := simulation_size pos
  have gates (ν : SmallName s) :
      HasQCirc Q advice (fun y => answers Q advice (SmallEntry.toEntry ⟨ν, y⟩)) (2008 * s ^ 7) :=
    (isNearlyBest_nearlyBest hQ ν.2.1).1.mono (by have := narrow ν; omega)
  -- By lazy sampling and presampling, each is very unlikely to win more often than β + 1/s.
  have each (P : Program (fun ν : SmallName s => ν.1.1) X Y s) :
      Likely (answers Q advice) (1 / 2 ^ (394 * s ^ 4 + 6 * s ^ 4)) fun τ =>
        (P.success game fun q : SmallEntry s => τ q.toEntry) ≤ β + 1 / s := by
    rw [← Nat.add_mul]
    refine .of_bad SmallEntry.toEntry toEntry_injective (fun τ => β + 1 / s < P.success game τ) (fun τ => not_le.1) ?_
    refine pr_success_gt_le pos le_one fun fixed short => ?_
    exact ex_success_le (p := fun q : SmallEntry s => answers Q advice q.toEntry) hQ narrow gates hard P hX hY fixed
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right short s)) _) room) large
  -- So it is likely that none does, and every circuit is one of them.
  refine (Likely.forall_of_few programs each).mono le_rfl fun τ all A small => ?_
  obtain ⟨P, rfl⟩ := exists_program (tabulates_gatesOf τ s) small
  exact all P

/-- Almost all tables keep a given game hard. It is enough to consider the least bound β that holds for quantum
circuits. -/
theorem likely_keepsGameHard (hQ : toffoliHadamard ⊆ Q) (Γ : Game) (pos : 0 < s) (hX : len Γ.In ≤ s)
    (hY : len Γ.Out ≤ s) :
    Likely (answers Q advice) (1 / 2 ^ (6 * s ^ 4)) fun τ =>
      KeepsGameHard (gatesOf τ) Q advice Γ.draw ((s + 1) ^ 26) s := by
  let success (A : Γ.In → Law Γ.Out) : ℝ := Γ.draw.ex fun g => (A g.1).pr (· ∈ g.2)
  have constant : HasQCirc Q advice (fun _ : Γ.In => Law.pure (0 : Γ.Out)) ((s + 1) ^ 26) := by
    refine (((IsProj.const 0).hasCirc (s := 0)).hasQCirc hQ).mono
      (le_trans ?_ (Nat.pow_le_pow_right s.succ_pos (show 2 ≤ 26 by omega)))
    rw [Nat.succ_eq_add_one]
    nlinarith
  let values : Set ℝ := success '' {A | HasQCirc Q advice A ((s + 1) ^ 26)}
  have one : 1 ∈ upperBounds values := by
    rintro _ ⟨A, -, rfl⟩
    exact Law.ex_le_const _ fun _ => Law.pr_le_one _ _
  obtain ⟨value, upper, least⟩ := Real.exists_isLUB (s := values) ⟨_, _, constant, rfl⟩ ⟨1, one⟩
  refine (likely_hardWith (game := Γ.draw) hQ pos hX hY (least one) fun A small => upper ⟨A, small, rfl⟩).mono le_rfl ?_
  intro τ stays β hard A small
  have le : value ≤ β := least (by rintro _ ⟨A, small, rfl⟩; exact hard A small)
  linarith [stays A small]

/-! ## All games and all tasks -/

/-- Few games of a family have an index of size at most s. -/
theorem few_indices (s : ℕ) : Few {i : List ℕ // indexSize i ≤ s} (s * (s + 1)) := by
  have recover (i : List ℕ) (small : i.sum ≤ s) : (i.map (Fin.ofNat (s + 1))).map Fin.val = i := by
    induction i with
    | nil => rfl
    | cons a i ih =>
      rw [List.sum_cons] at small
      exact congrArg₂ List.cons (Nat.mod_eq_of_lt (by omega)) (ih (by omega))
  refine ((Few.of_card_le (Nat.card_fin (s + 1)).le).lists s).of_injective
    (fun i => ⟨i.1.map (Fin.ofNat (s + 1)), (List.length_map _).trans_le (le_trans (Nat.le_add_left ..) i.2)⟩)
      fun i j same => ?_
  have maps : i.1.map (Fin.ofNat (s + 1)) = j.1.map (Fin.ofNat (s + 1)) := congrArg Subtype.val same
  refine Subtype.ext ((recover i.1 (le_trans (Nat.le_add_right ..) i.2)).symm.trans ?_)
  rw [maps, recover j.1 (le_trans (Nat.le_add_right ..) j.2)]

/-- A form of Proposition 30.10: one table serves for all tasks, and for all the games of a family at all costs. -/
theorem exists_gates (hQ : toffoliHadamard ⊆ Q) (advice : Advice) (Γ : List ℕ → Game) :
    ∃ G, Simulates G Q advice ∧ ∀ s i, 0 < s → indexSize i ≤ s → len (Γ i).In ≤ s → len (Γ i).Out ≤ s →
      KeepsGameHard G Q advice (Γ i).draw ((s + 1) ^ 26) s := by
  have weaken {a b : ℕ} {P : (Entry → F2) → Prop} (h : Likely (answers Q advice) (1 / 2 ^ a) P) (le : b ≤ a) :
      Likely (answers Q advice) (1 / 2 ^ b) P :=
    h.mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two le)) fun _ holds => holds
  -- For each s, it is likely that all tasks of size s have a good copy,
  have tasks (s : ℕ) (pos : 0 < s) :
      Likely (answers Q advice) (1 / 2 ^ (s + 2)) fun τ => ∀ θ : SamplerPair s, HasGoodCopy Q advice θ τ :=
    .forall_of_few (few_tasks s) fun θ => weaken (likely_hasGoodCopy pos θ) (by nlinarith)
  -- and that all games whose index and lengths are at most s stay hard at the cost s.
  have games (s : ℕ) (pos : 0 < s) : Likely (answers Q advice) (1 / 2 ^ (s + 2)) fun τ => ∀ i : {i // indexSize i ≤ s},
      len (Γ i.1).In ≤ s ∧ len (Γ i.1).Out ≤ s → KeepsGameHard (gatesOf τ) Q advice (Γ i.1).draw ((s + 1) ^ 26) s := by
    refine .forall_of_few (few_indices s) fun i => .imp (fun fits => ?_) (by positivity)
    refine weaken (likely_keepsGameHard hQ (Γ i.1) pos fits.1 fits.2) ?_
    linarith [Nat.le_self_pow four_ne_zero s, Nat.pow_le_pow_right pos (show 2 ≤ 4 by omega)]
  -- By compactness, one table does both for every s.
  obtain ⟨τ, good⟩ := exists_forall_of_likely fun s => Likely.imp (c := 0 < s)
    (fun pos => ((tasks s pos).and (games s pos)).mono (δ' := 1 / 2 ^ (s + 1)) (le_of_eq (by ring)) fun _ both => both)
    (by positivity)
  exact ⟨gatesOf τ, simulates_gatesOf hQ fun w pos => (good w pos).1,
    fun s i pos index hX hY => (good s pos).2 ⟨i, index⟩ ⟨hX, hY⟩⟩

end ThreeXors.PostQuantum.FixingAnswers
