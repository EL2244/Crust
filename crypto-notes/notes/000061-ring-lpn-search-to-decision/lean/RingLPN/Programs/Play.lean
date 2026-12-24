import RingLPN.Definitions
import Shared.Probability.Basic

/-! # Random steps, one after the other

`play step k` is the list of `k` successive draws, each of which may depend on the earlier ones. The bits that an oracle
program receives have this form. The lemmas here say how two plays follow each other, and how a play of plays is one long
play. -/

noncomputable section
namespace RingLPN

variable {B C : Type}

/-- The outcomes of `k` steps. After the outcomes `h`, the next one is drawn from `step h`. -/
def play (step : List B → Law B) : ℕ → Law (List B)
  | 0 => .pure []
  | k + 1 => (play step k).bind fun h => (step h).map fun b => h ++ [b]

variable {step step' : List B → Law B} {k r s : ℕ}

theorem length_of_mem_play {h : List B} (mem : h ∈ (play step k).support) : h.length = k := by
  induction k generalizing h with
  | zero => simpa [play] using mem
  | succ k ih =>
    obtain ⟨h', earlier, last⟩ := Law.mem_support_bind.1 mem
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 last
    simp [ih earlier]

theorem play_congr (eq : ∀ h, h.length < k → step h = step' h) : play step k = play step' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [play, play, ih fun h lt => eq h (by omega)]
    exact Law.bind_congr_support _ fun h mem => by rw [eq h (by rw [length_of_mem_play mem]; omega)]

theorem close_play {ε : ℝ} (close : ∀ h, Close ε (step h) (step' h)) : ∀ k : ℕ, Close (k * ε) (play step k) (play step' k)
  | 0 => .of_eq rfl (by simp)
  | k + 1 => ((close_play close k).bind_bind fun h => (close h).map _).mono (by push_cast; linarith)

theorem play_add (step : List B → Law B) (r s : ℕ) :
    play step (r + s) = (play step r).bind fun h => (play (fun h' => step (h ++ h')) s).map fun h' => h ++ h' := by
  induction s with
  | zero => simp [play]
  | succ s ih =>
    rw [← add_assoc, play, ih]
    simp [play]

/-- Further steps do not disturb the earlier ones. -/
theorem play_take (step : List B → Law B) (le : r ≤ s) : (play step s).map (List.take r) = play step r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [play_add, Law.bind_map]
  refine (Law.bind_congr_support _ fun h mem => ?_).trans (Law.bind_pure _)
  simp [List.take_left' (length_of_mem_play mem)]

/-- One play followed by another is a play. -/
theorem play_append (first : List B → Law B) (second : List B → List B → Law B) (out : List B → List B → C) (r s : ℕ) :
    ((play first r).bind fun h => (play (second h) s).map (out h)) =
      (play (fun h => if h.length < r then first h else second (h.take r) (h.drop r)) (r + s)).map fun h =>
        out (h.take r) (h.drop r) := by
  rw [play_add, Law.bind_map]
  conv_rhs => rw [play_congr (step' := first) (k := r) fun h lt => ite_eq_left lt]
  refine Law.bind_congr_support _ fun h mem => ?_
  obtain rfl := length_of_mem_play mem
  simp

/-- Steps that ignore the earlier outcomes are independent. -/
theorem play_independent (μ : Fin k → Law B) (eq : ∀ h (lt : h.length < k), step h = μ ⟨h.length, lt⟩) :
    play step k = (Law.pi μ).map List.ofFn := by
  induction k with
  | zero => rw [Law.pi_of_isEmpty μ Fin.elim0]; rfl
  | succ k ih =>
    rw [play, ih (fun i => μ i.castSucc) fun h lt => eq h _, Law.pi_finSnoc μ, Law.map_bind, Law.bind_map]
    refine Law.bind_congr _ fun x => ?_
    rw [eq _ (by simp), Law.map_map]
    simp only [List.length_ofFn, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    rfl

/-! ## A play of plays -/

/-- The first `k` blocks of length `r`. -/
def blocks (r k : ℕ) (h : List B) : List (List B) := (List.range k).map fun i => (h.drop (i * r)).take r

theorem blocks_append {h : List B} (length : h.length = k * r) (h' : List B) : blocks r k (h ++ h') = blocks r k h :=
  List.map_congr_left fun i hi => by
    have fits : i * r + r ≤ k * r := Nat.succ_mul i r ▸ Nat.mul_le_mul_right r (List.mem_range.1 hi)
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- `k` plays of length `r` are one play of length `k * r`, cut into blocks. -/
theorem play_blocks (step : List (List B) → List B → Law B) (r k : ℕ) :
    play (fun l => play (step l) r) k =
      (play (fun h => step (blocks r (h.length / r) h) (h.drop (h.length / r * r))) (k * r)).map (blocks r k) := by
  induction k with
  | zero => simp [play, blocks]
  | succ k ih =>
    rw [play, ih, Nat.succ_mul, play_add, Law.map_bind, Law.bind_map]
    refine Law.bind_congr_support _ fun h mem => ?_
    have length := length_of_mem_play mem
    conv_rhs => rw [Law.map_map, play_congr (step' := step (blocks r k h)) fun h' lt => by
      have index : (h ++ h').length / r = k :=
        Nat.div_eq_of_lt_le (by simp [length]) (by simpa [length, Nat.succ_mul] using lt)
      rw [index, blocks_append length, List.drop_left' length]]
    refine Law.map_congr_support _ fun h' mem' => ?_
    rw [← blocks_append length h']
    simp [blocks, List.range_succ, List.drop_left' length, List.take_of_length_le (length_of_mem_play mem').le]

/-- The outcomes that the raw draws `l` stand for, if the draw `c` stands for `out h c` after the outcomes `h`. -/
def interpret (out : List B → C → B) (l : List C) : List B := l.foldl (fun h c => h ++ [out h c]) []

theorem play_map (μ : List B → Law C) (out : List B → C → B) (k : ℕ) :
    play (fun h => (μ h).map (out h)) k = (play (fun l => μ (interpret out l)) k).map (interpret out) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [play, ih, interpret]

end RingLPN
