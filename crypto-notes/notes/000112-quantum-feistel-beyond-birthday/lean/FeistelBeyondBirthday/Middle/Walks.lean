import FeistelBeyondBirthday.Middle.Centring
import FeistelBeyondBirthday.ListRecovery

/-! # Random plaintexts rarely collide

Fix a key, and let `t` uniform plaintexts walk through the rounds, with a kick after each round. Reveal them one at a time. Each
must land among the entries that the earlier ones read if it is to add a collision, and by list recovery that is unlikely to happen
often. We say so with an exponential moment, which gives a weight `z > 1` to each collision. The paper uses Lemma 12.3 and a
union bound instead (Step 3 in the proof of Proposition 12.1). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
variable {G : Type} [DecidableEq G] {s t m : ℕ} {z M : ℝ}

/-- The weight of a sequence of entries: `z` for each round at which it lies in the list of that round. -/
def hitWeight (z : ℝ) (L : Fin s → Finset G) (y : Fin s → G) : ℝ := ∏ h, if y h ∈ L h then z else 1

theorem hitWeight_eq (L : Fin s → Finset G) (y : Fin s → G) : hitWeight z L y = z ^ #{h | y h ∈ L h} := by
  rw [hitWeight, ← prod_filter, prod_const]

theorem one_le_hitWeight (hz : 1 ≤ z) (L : Fin s → Finset G) (y : Fin s → G) : 1 ≤ hitWeight z L y :=
  hitWeight_eq (z := z) L y ▸ one_le_pow₀ hz

/-- The random sequence of entries `read ω` rarely hits lists of `m` entries: its mean weight is at most `M`. -/
def RarelyHits {Ω : Type} [Finite Ω] [Nonempty Ω] (read : Ω → Fin s → G) (m : ℕ) (z M : ℝ) : Prop :=
  ∀ L : Fin s → Finset G, (∀ h, #(L h) ≤ m) → ((unif Ω).ex fun ω => hitWeight z L (read ω)) ≤ M

/-- The weight of the entries that a tuple reads in one round: `z` for each plaintext that repeats an earlier entry. -/
def repeatWeight (z : ℝ) (y : Fin t → G) : ℝ := z ^ (t - #(univ.image y))

theorem repeatWeight_succ (y : Fin (t + 1) → G) : repeatWeight z y =
    (if y 0 ∈ univ.image fun a : Fin t => y a.succ then z else 1) * repeatWeight z fun a : Fin t => y a.succ := by
  have image : univ.image y = insert (y 0) (univ.image fun a : Fin t => y a.succ) := by
    ext v; simp [Fin.exists_fin_succ, eq_comm]
  have le : #(univ.image fun a : Fin t => y a.succ) ≤ t := card_image_le.trans (by simp)
  rw [repeatWeight, repeatWeight, image]
  split_ifs with h
  · rw [insert_eq_of_mem h, Nat.succ_sub le, pow_succ']
  · rw [card_insert_of_notMem h, Nat.add_sub_add_right, one_mul]

/-- Reveal independent walks one at a time, and take the entries of the others as the lists. -/
theorem RarelyHits.tuple {Ω : Type} [Finite Ω] [Nonempty Ω] {read : Ω → Fin s → G} (h : RarelyHits read m z M) (hz : 0 ≤ z)
    (hM : 0 ≤ M) (ht : t ≤ m) : ((unif (Fin t → Ω)).ex fun ω => ∏ h, repeatWeight z fun a => read (ω a) h) ≤ M ^ t := by
  induction t with
  | zero => simp [repeatWeight]
  | succ t ih =>
    rw [ex_unif_succ, Law.ex_comm, pow_succ']
    simp only [repeatWeight_succ, Fin.cons_zero, Fin.cons_succ, prod_mul_distrib, Law.ex_mul_const]
    refine le_trans (Law.ex_mono _ fun ω => mul_le_mul_of_nonneg_right (h _ fun _ => card_image_le.trans (by simp; omega))
      (prod_nonneg fun _ _ => pow_nonneg hz _)) ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) hM

variable [AddCommGroup G]

/-- The entries that `x` reads when it gets the kick `k h` after round `h`. -/
def walk : {s : ℕ} → (Fin s → G → G) → (Fin s → Kick (G × G)) → G × G → Fin s → G
  | 0, _, _, _ => Fin.elim0
  | _ + 1, f, k, x => Fin.cons x.2 (walk (Fin.tail f) (Fin.tail k) (kick (k 0) (feistelRound (f 0) x)))

omit [DecidableEq G] in
/-- A single walk reads one entry of each table, so it cannot tell a table of shifts from a constant shift. -/
theorem exists_walk_eq (g ψ : Fin s → G → G) (k : Fin s → Kick (G × G)) (x : G × G) :
    ∃ y : Fin s → G, walk (g + ψ) k x = walk (g + fun h _ => ψ h (y h)) k x := by
  induction s generalizing x with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ s ih =>
    obtain ⟨y, hy⟩ := ih (Fin.tail g) (Fin.tail ψ) (Fin.tail k) (kick (k 0) (feistelRound (g 0 + ψ 0) x))
    exact ⟨Fin.cons x.2 y, congrArg (Fin.cons (α := fun _ => G) x.2) hy⟩

theorem hitWeight_entry_succ (f : Fin (s + 1) → G → G) (L : Fin (s + 1) → Finset G) (x : G × G) :
    (hitWeight z L fun h => entry f h x) = (if x.2 ∈ L 0 then z else 1) *
      hitWeight z (Fin.tail L) fun h => entry (Fin.tail f) h (feistelRound (f 0) x) := by
  simp only [hitWeight, Fin.prod_univ_succ, entry, Fin.val_succ, firstRounds_tail]
  rfl

variable [Fintype G]

/-- List recovery says that a uniform plaintext rarely hits short lists. -/
theorem rarelyHits_of_listRecoverable {f : Fin s → G → G} {Δ : ℝ} (hf : ListRecoverable f Δ) (hΔ : 1 ≤ Δ) (hz : 1 ≤ z)
    (hzs : z ^ s ≤ Fintype.card G) (hzm : z ^ 24 * m ≤ Fintype.card G) :
    RarelyHits (fun x (h : Fin s) => entry f h x) m z (2 ^ s * Δ) := by
  intro L hL
  set B := (Fintype.card G : ℝ) with hB
  have B_pos : 0 < B := Nat.cast_pos.2 Fintype.card_pos
  have z_pos : 0 < z := by linarith
  have m_le : (m : ℝ) ≤ B := (le_mul_of_one_le_left m.cast_nonneg (one_le_pow₀ hz)).trans hzm
  have one (P : Finset (Fin s)) : ((unif (G × G)).ex fun x => if ∀ h ∈ P, entry f h x ∈ L h then z ^ #P else 0) ≤ Δ := by
    let T : Finset (G × G) := {x | ∀ h ∈ P, entry f h x ∈ L h}
    have inside (h) (hh : h ∈ P) : T.image (entry f h) ⊆ L h := image_subset_iff.2 fun x hx => (mem_filter.1 hx).2 h hh
    have bound := hf m (P.image Fin.val) T (by simp [subset_iff])
      (forall_mem_image.2 fun h hh => (card_le_card (inside h hh)).trans (hL h))
    rw [card_image_of_injective _ Fin.val_injective, ← hB] at bound
    rw [Law.ex_ite, mul_zero, add_zero, pr_unif, Fintype.card_prod, Nat.cast_mul, ← hB, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    rw [mul_max_of_nonneg _ _ (by linarith)] at bound
    rcases le_max_iff.1 bound with few | thinned
    · have : z ^ #P ≤ B := (pow_le_pow_right₀ hz (by simpa using card_le_univ P)).trans hzs
      calc _ ≤ Δ * B * B := by gcongr; exact few.trans (by gcongr)
        _ = _ := mul_assoc ..
    · have : z ^ #P = (z ^ 24) ^ (#P / 24 : ℝ) := by
        rw [← Real.rpow_natCast z 24, ← Real.rpow_mul z_pos.le, ← Real.rpow_natCast]; congr 1; push_cast; ring
      calc _ ≤ Δ * (B ^ 2 * (m / B) ^ (#P / 24 : ℝ)) * z ^ #P := by gcongr
        _ = Δ * (B * B) * (z ^ 24 * m / B) ^ (#P / 24 : ℝ) := by
          rw [this, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one (by positivity) ((div_le_one B_pos).2 hzm) (by positivity))
  calc _ ≤ (unif (G × G)).ex fun x => ∑ P : Finset (Fin s), if ∀ h ∈ P, entry f h x ∈ L h then z ^ #P else 0 := by
        refine Law.ex_mono _ fun x => le_trans ?_ (single_le_sum (fun P _ => by split_ifs <;> positivity)
          (mem_univ ({h | entry f h x ∈ L h} : Finset (Fin s))))
        rw [hitWeight_eq, ite_eq_left (by simp)]
    _ ≤ ∑ _P : Finset (Fin s), Δ := by rw [Law.ex_sum]; exact sum_le_sum fun P _ => one P
    _ = _ := by simp

/-- Kicks cut a walk into segments, each of which follows a uniform plaintext. Each segment after the first costs a factor `M`. -/
theorem ex_hitWeight_walk_le {f : Fin s → G → G} (hf : RarelyHits (fun x (h : Fin s) => entry f h x) m z M) (hz : 1 ≤ z)
    (hM : 1 ≤ M) {L : Fin s → Finset G} (hL : ∀ h, #(L h) ≤ m) (x : G × G) :
    ((unif _).ex fun k => hitWeight z L (walk f k x)) ≤ M ^ s * hitWeight z L fun h => entry f h x := by
  induction s generalizing x with
  | zero => simp [hitWeight]
  | succ s ih =>
    have tail : RarelyHits (fun x (h : Fin s) => entry (Fin.tail f) h x) m z M := fun L hL => by
      have := hf (Fin.cons ∅ L) (Fin.cases (by simp) hL)
      simp only [hitWeight_entry_succ, Fin.cons_zero, notMem_empty, ite_false, one_mul, Fin.tail_cons] at this
      exact (ex_unif_equiv (feistelRound (f 0)) _).symm.trans_le this
    let W (x : G × G) : ℝ := (unif _).ex fun k => hitWeight z (Fin.tail L) (walk (Fin.tail f) k x)
    have stays (x) : W x ≤ _ := ih tail (L := Fin.tail L) (fun h => hL h.succ) x
    have kicked : (unif _).ex W ≤ M ^ s * M := by
      refine (Law.ex_mono _ stays).trans ?_
      rw [Law.ex_const_mul]
      exact mul_le_mul_of_nonneg_left (tail _ fun h => hL h.succ) (by positivity)
    calc _ = (if x.2 ∈ L 0 then z else 1) * (unif _).ex fun k => W (kick k (feistelRound (f 0) x)) := by
          simp only [ex_unif_succ, W, ← Law.ex_const_mul, hitWeight, Fin.prod_univ_succ]
          rfl
      _ ≤ _ := by
          rw [hitWeight_entry_succ, mul_left_comm, ex_unif_pair, ex_unif_bool, pow_succ]
          refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> linarith)
          simp only [kick, Bool.false_eq_true, ite_false, ite_true, add_zero, Law.ex_const, ex_unif_injective (add_right_injective _) W]
          have one := one_le_hitWeight hz (Fin.tail L) fun h => entry (Fin.tail f) h (feistelRound (f 0) x)
          have h₁ := (stays (feistelRound (f 0) x)).trans
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM) (by linarith))
          have h₂ := kicked.trans (le_mul_of_one_le_right (by positivity) one)
          linarith

/-- If plaintexts rarely hit lists under each constant shift of `g`, then walks rarely do so under *every* table of shifts. -/
theorem rarelyHits_walk {g ψ : Fin s → G → G} {S : Finset G} (hψ : ∀ h y, ψ h y ∈ S) (hz : 1 ≤ z) (hM : 1 ≤ M)
    (hg : ∀ u ∈ Fintype.piFinset fun _ : Fin s => S, RarelyHits (fun x (h : Fin s) => entry (g + fun h _ => u h) h x) m z M) :
    RarelyHits (fun ω : (G × G) × (Fin s → Kick (G × G)) => walk (g + ψ) ω.2 ω.1) m z (#S ^ s * M ^ (s + 1)) := fun L hL =>
  calc _ ≤ (unif ((G × G) × (Fin s → Kick (G × G)))).ex fun ω =>
        ∑ u ∈ Fintype.piFinset fun _ : Fin s => S, hitWeight z L (walk (g + fun h _ => u h) ω.2 ω.1) := by
        refine Law.ex_mono _ fun ω => ?_
        obtain ⟨y, hy⟩ := exists_walk_eq g ψ ω.2 ω.1
        simp only [hy]
        exact single_le_sum (f := fun u : Fin s → G => hitWeight z L (walk (g + fun h _ => u h) ω.2 ω.1))
          (fun _ _ => zero_le_one.trans (one_le_hitWeight hz ..)) (Fintype.mem_piFinset.2 fun h => hψ h (y h))
    _ ≤ ∑ _u ∈ Fintype.piFinset fun _ : Fin s => S, M ^ (s + 1) := by
        rw [Law.ex_sum]
        refine sum_le_sum fun u hu => ?_
        rw [ex_unif_pair, pow_succ]
        refine (Law.ex_mono _ (ex_hitWeight_walk_le (hg u hu) hz hM hL)).trans ?_
        rw [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left (hg u hu L hL) (by positivity)
    _ = _ := by simp

end Middle

end FeistelBeyondBirthday
