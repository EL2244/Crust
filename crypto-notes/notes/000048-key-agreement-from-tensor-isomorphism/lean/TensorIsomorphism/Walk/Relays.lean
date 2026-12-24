import TensorIsomorphism.Walk.Runs

/-!
# Bob can read Alice's bit, and a relay looks like a stop

These are the conditions (i), (ii) and (iii) in the proof of Theorem 7.4.
-/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography Function

variable {𝓛 : Ladder} {ζ δ : ℝ} {size : ℕ}

/-! ## (i) Read -/

/-- Every pair on Bob's route is live. -/
theorem Valid.route_live (valid : 𝓛.Valid ζ δ size) {B : 𝓛.Bob} (start : 𝓛.Live 0 B.start.1 B.start.2) (ρ) :
    ∀ j h, 𝓛.Live j (B.route ρ j h).1 (B.route ρ j h).2
  | 0, _ => start
  | j + 1, h => valid.mask_live (j + 1) h.le _ _ _
    (valid.correct_child j (by omega) _ _ _ (valid.route_live start ρ j (by omega)))

theorem Valid.exists_last (valid : 𝓛.Valid ζ δ size) : ∃ j : 𝓛.Round, j + 1 = 𝓛.L :=
  ⟨⟨_, Nat.sub_one_lt_of_lt valid.one_le⟩, Nat.sub_add_cancel valid.one_le⟩

theorem read_eq_one_iff {j : 𝓛.Round} (last : j + 1 = 𝓛.L) (a : F2) (A : 𝓛.Alice) (B : 𝓛.Bob) :
    (talk a .read A B).2 = 1 ↔ 𝓛.Z (j + 1) ((A.reply a j (B.object A.ρ j)).2 (B.choice A.ρ j)) := by
  simp only [talk, Bob.guess, requests_onRoute a .read A B _ rfl, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun ⟨i, eq, accepts⟩ => by obtain rfl : i = j := Fin.ext (by omega); exact accepts,
    fun accepts => ⟨j, last, accepts⟩⟩

/-- If `a = 1`, Read tests a masked copy of the correct child, which is live. -/
theorem Valid.read_one (valid : 𝓛.Valid ζ δ size) : ∀ p ∈ (𝓛.run.read 1).support, p.2 = 1 := by
  simp only [run, talks, bob, Law.mem_support_bind, Law.mem_support_map]
  rintro _ ⟨A, -, _, ⟨start, mem, masks, -, fresh, -, rfl⟩, rfl⟩
  obtain ⟨j, last⟩ := valid.exists_last
  have accepts : ∀ x w, 𝓛.Live (j + 1) x w → 𝓛.Z (j + 1) x := by rw [last]; exact valid.read.1
  exact (read_eq_one_iff last ..).2 (A.reply_one .. ▸ accepts _ _ (valid.mask_live _ last.le _ _ _
    (valid.correct_child j j.2 _ _ _
      (valid.route_live (B := ⟨start, masks, fresh⟩) (valid.top.2 start mem) A.ρ j j.2))))

/-- If `a = 0`, it tests a fresh sample. -/
theorem Valid.read_zero (valid : 𝓛.Valid ζ δ size) : (𝓛.run.read 0).pr (·.2 = 1) ≤ δ := by
  classical
  obtain ⟨j, last⟩ := valid.exists_last
  have rare : (𝓛.μ (j + 1)).pr (𝓛.Z (j + 1)) ≤ δ := by rw [last]; exact valid.read.2.1
  simp only [run, talks, Law.pr_bind, Law.pr_map, read_eq_one_iff last, Alice.reply_zero]
  simp only [Law.pr_eq] at rare ⊢
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun B => (redraw_answer j (B.choice · j) _).trans_le (Law.ex_le_const _ fun A => ?_)
  simpa only [Alice.withAnswer_ρ, Alice.withAnswer_fresh] using rare

/-! ## (ii) If `a = 1`, a relay is a stop -/

/-- Bob masks a masked copy of the correct child, and masks erase history. -/
theorem Valid.relay_one (valid : 𝓛.Valid ζ δ size) (i : 𝓛.Round) (h : i + 1 < 𝓛.L) :
    𝓛.run.relay 1 (i + 1) = 𝓛.run.stop 1 (i + 1) := by
  ext φ
  simp only [ex_relay 1 φ i h, ex_stop_succ 1 φ i h, Alice.reply_one, valid.erases _ h.le, Bob.correctChild]

theorem Valid.balanced (valid : 𝓛.Valid ζ δ size) : 𝓛.run.Balanced δ where
  one_le := valid.one_le
  read_requests a := by simp only [run, talks, talk, Law.bind_map, Law.map_map, requests_read, requests_stop]
  read_one := valid.read_one
  read_zero := valid.read_zero
  le_half := valid.read.2.2
  relay_one i h := valid.relay_one ⟨i, Nat.lt_of_succ_lt h⟩ h

/-! ## (iii) If `a = 0`, a relay looks like a stop one level up -/

variable (i : 𝓛.Round) (h : i + 1 < 𝓛.L)

/-- The run `Stop_i` for `a = 0`, with a given pair in place of the correct answer of round `i` and the next request. -/
def surround (pair : Law (𝓛.X (i + 1) × 𝓛.X (i + 1))) : Law 𝓛.Transcript :=
  𝓛.bob.bind fun B => 𝓛.alice.bind fun A => pair.map fun p =>
    dialogue 0 (A.withAnswer i (B.choice A.ρ i) p.1) (update (B.stopAt A.ρ i) ⟨i + 1, h⟩ p.2)

theorem relay_zero : 𝓛.run.relay 0 (i + 1) = surround i h (maskedPair (𝓛.μ (i + 1)) (𝓛.mask (i + 1))) := by
  ext φ
  rw [ex_relay 0 φ i h, Law.ex_comm]
  refine 𝓛.bob.ex_congr fun B => (redraw_answer i (B.choice · i) _).trans ?_
  simp only [Alice.reply_zero, Alice.withAnswer_ρ, Alice.withAnswer_fresh]
  rfl

theorem stop_zero : 𝓛.run.stop 0 i = surround i h ((𝓛.μ (i + 1)).prod (𝓛.μ (i + 1))) := by
  ext φ
  rw [ex_stop, Law.ex_congr _ fun A => redraw_fresh ⟨i + 1, h⟩ _, Law.ex_comm]
  refine 𝓛.bob.ex_congr fun B => (redraw_answer i (B.choice · i) _).trans ?_
  simp only [B.stopAt_withFresh _ (j := ⟨i + 1, h⟩) i.val.lt_succ_self]
  rfl

/-- Everything but that pair can be wired into the circuit, so `ε₁ = ε`. -/
theorem relay_looks_like_stop {V : Type} [Bits V] {Eve : V → Law F2} {w : ℕ} {ε : ℝ}
    (hide : Fools Eve w ε (maskedPair (𝓛.μ (i + 1)) (𝓛.mask (i + 1))) ((𝓛.μ (i + 1)).prod (𝓛.μ (i + 1))))
    (h : i + 1 < 𝓛.L) : Fools Eve w ε (𝓛.run.relay 0 (i + 1)) (𝓛.run.stop 0 i) := by
  classical
  rw [relay_zero i h, stop_zero i h]
  refine .bind _ fun B _ => .bind _ fun A _ => hide.map_proj (.pi fun j => ?_)
  have requests : IsProj fun p : 𝓛.X (i + 1) × 𝓛.X (i + 1) => update (B.stopAt A.ρ i) ⟨i + 1, h⟩ p.2 :=
    .update _ (.const _) IsProj.id.snd
  have answers : IsProj fun p : 𝓛.X (i + 1) × 𝓛.X (i + 1) => (A.withAnswer i (B.choice A.ρ i) p.1).fresh :=
    .update i (.const A.fresh) (.update _ (.const _) IsProj.id.fst)
  simp only [dialogue, Alice.reply_zero, Alice.withAnswer_ρ]
  exact ((IsProj.apply j).comp requests).prodMk ((IsProj.const (A.ρ j)).prodMk ((IsProj.apply j).comp answers))

end TensorIsomorphism.Ladder
