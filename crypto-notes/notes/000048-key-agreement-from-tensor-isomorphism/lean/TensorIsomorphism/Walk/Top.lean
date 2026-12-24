import TensorIsomorphism.Walk.Runs

/-!
# At the top of the ladder, Alice's bit is hidden

This is condition (iv) in the proof of Theorem 7.4. Under `Stop_0` the requests are independent samples, so the rounds
are independent. Within a round the masked children are replaced by fresh samples one at a time. The reduction presents
its challenge as a child, and invents a parent for it.
-/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography Function Classical

variable (𝓛 : Ladder) (j : ℕ)

/-- A sample at level `j`, with public coins. -/
def parents : Law (𝓛.X j × 𝓛.Coins j) := (𝓛.μ j).prod (𝓛.move j).coins

/-- A parent beside a masked copy of its child `u`. -/
def besideChild (u : 𝓛.Child j) : Law ((𝓛.X j × 𝓛.Coins j) × 𝓛.X (j + 1)) :=
  (𝓛.parents j).bind fun p => law fun g => (p, 𝓛.mask (j + 1) g ((𝓛.move j).child u p.1 p.2))

/-- A parent beside a fresh sample. -/
def besideSample : Law ((𝓛.X j × 𝓛.Coins j) × 𝓛.X (j + 1)) := (𝓛.parents j).prod (𝓛.μ (j + 1))

/-- A mask and a fresh sample for each child. -/
def listCoins : Law ((𝓛.Child j → 𝓛.G (j + 1)) × (𝓛.Child j → 𝓛.X (j + 1))) :=
  ((unif (𝓛.G (j + 1))).iid _).prod ((𝓛.μ (j + 1)).iid _)

/-- The list that has masked children at the places `U` and fresh samples elsewhere. -/
def mixedList (U : Finset (𝓛.Child j)) (c : (𝓛.Child j → 𝓛.G (j + 1)) × (𝓛.Child j → 𝓛.X (j + 1)))
    (p : 𝓛.X j × 𝓛.Coins j) (u : 𝓛.Child j) : 𝓛.X (j + 1) :=
  if u ∈ U then 𝓛.mask (j + 1) (c.1 u) ((𝓛.move j).child u p.1 p.2) else c.2 u

/-- A round in which a fresh sample is answered by such a list. -/
def mixedRound (U : Finset (𝓛.Child j)) : Law (𝓛.X j × 𝓛.Reply j) :=
  (𝓛.listCoins j).bind fun c => (𝓛.parents j).map fun p => (p.1, p.2, 𝓛.mixedList j U c p)

variable {𝓛 j} {ζ δ ε : ℝ} {sampler answers : ℕ} {V : Type} [Bits V] {Eve : V → Law F2}

/-- Under `Stop_0` the rounds are independent. -/
theorem Valid.stop_top (valid : 𝓛.Valid ζ δ sampler) (a : F2) :
    𝓛.run.stop a 0 = Law.pi fun j : 𝓛.Round => 𝓛.mixedRound j (if a = 1 then .univ else ∅) := by
  have samples (ρ) (ψ : (∀ j : 𝓛.Round, 𝓛.X j) → ℝ) :
      (𝓛.bob.ex fun B => ψ (B.stopAt ρ 0)) = (Law.pi fun j : 𝓛.Round => 𝓛.μ j).ex ψ := by
    have first (B : 𝓛.Bob) : B.stopAt ρ 0 = update B.fresh ⟨0, valid.one_le⟩ B.start.1 :=
      eq_update_iff.2 ⟨rfl, fun j ne => ite_eq_right fun le => ne (Fin.ext (Nat.le_zero.1 le))⟩
    rw [Law.ex_pi_update _ ⟨0, valid.one_le⟩ ψ, Law.ex_comm]
    simp only [bob, Law.ex_bind, Law.ex_map, first, Law.ex_const, ← valid.top.1]
  ext φ
  simp only [ex_stop, fun A : 𝓛.Alice => samples A.ρ fun y => φ (dialogue a A y)]
  simp only [alice, mixedRound, listCoins, parents, Law.pi_bind, Law.pi_map, Law.pi_prod, Law.ex_bind,
    Law.ex_map, Law.ex_prod]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun masks => (Law.ex_comm ..).trans (Law.ex_congr _ fun fresh =>
    (Law.ex_comm ..).trans (Law.ex_congr _ fun y => Law.ex_congr _ fun ρ => congrArg φ (funext fun j => ?_))))
  by_cases h : a = 1 <;> simp [dialogue, Alice.reply, mixedList, h, funext_iff]

/-- One answer can be drawn apart from the others. -/
theorem mixedRound_eq (U : Finset (𝓛.Child j)) (u : 𝓛.Child j) : 𝓛.mixedRound j U =
    (𝓛.listCoins j).bind fun c => (if u ∈ U then 𝓛.besideChild j u else 𝓛.besideSample j).map fun (p, x) =>
      (p.1, p.2, update (𝓛.mixedList j (U.erase u) c p) u x) := by
  ext φ
  simp only [mixedRound, listCoins, Law.ex_bind, Law.ex_map, Law.ex_prod]
  split_ifs with mem
  · -- Draw the mask of child `u` last.
    refine (Law.ex_pi_update _ u _).trans (Law.ex_congr _ fun masks => ?_)
    refine (Law.ex_comm ..).trans (Law.ex_congr _ fun fresh => ?_)
    refine (Law.ex_comm ..).trans ((𝓛.parents j).ex_congr fun p => (unif _).ex_congr fun g => ?_)
    exact congrArg (fun e => φ (p.1, p.2, e)) (eq_update_iff.2 (by simp +contextual [mixedList, mem]))
  · -- Draw the fresh sample for child `u` last.
    refine Law.ex_congr _ fun masks => (Law.ex_pi_update _ u _).trans (Law.ex_congr _ fun fresh => ?_)
    refine (Law.ex_comm ..).trans ((𝓛.parents j).ex_congr fun p => (𝓛.μ (j + 1)).ex_congr fun x => ?_)
    exact congrArg (fun e => φ (p.1, p.2, e)) (eq_update_iff.2 (by simp +contextual [mixedList, mem]))

/-- **Seeing the parent does not help,** since anyone could have made one up. -/
theorem Valid.child_looks_fresh (valid : 𝓛.Valid ζ δ sampler) (lt : j < 𝓛.L) {w : ℕ}
    (hide : Fools Eve (sampler + w) ε (maskedPair (𝓛.μ (j + 1)) (𝓛.mask (j + 1))) ((𝓛.μ (j + 1)).prod (𝓛.μ (j + 1))))
    (u : 𝓛.Child j) : Fools Eve w (ε + 2 * ζ) (𝓛.besideChild j u) (𝓛.besideSample j) := by
  obtain ⟨invent, small, close⟩ := valid.preimage_sampling j lt u
  let reduce (pair : Law (𝓛.X (j + 1) × 𝓛.X (j + 1))) := invent.bind fun f => pair.map fun p => (f p.1, p.2)
  have masked : Close ζ (reduce (maskedPair (𝓛.μ (j + 1)) (𝓛.mask (j + 1)))) (𝓛.besideChild j u) := by
    rw [show reduce (maskedPair (𝓛.μ _) (𝓛.mask _)) = _ from
      invent.bind_comm (𝓛.μ (j + 1)) fun f x => law fun g => (f x, 𝓛.mask _ g x)]
    exact close.bind_left fun q => law fun g => (q.1, 𝓛.mask (j + 1) g q.2)
  have fresh : Close ζ (reduce ((𝓛.μ (j + 1)).prod (𝓛.μ (j + 1)))) (𝓛.besideSample j) := by
    rw [show reduce ((𝓛.μ _).prod (𝓛.μ _)) = _ from
      invent.bind_comm (𝓛.μ (j + 1)) fun f x => (𝓛.μ (j + 1)).map (f x, ·)]
    exact close.bind_left fun q => (𝓛.μ (j + 1)).map (q.1, ·)
  have middle : Fools Eve w ε (reduce _) (reduce _) := .bind _ fun f mem =>
    hide.map (((small f mem).comp_proj IsProj.id.fst).prodMk (t := 0) IsProj.id.snd.hasCirc)
  exact (((Fools.of_close masked.symm).trans middle).trans (.of_close fresh)).mono le_rfl (by linarith)

/-- Condition (iv), with `ε₀ = D (ε + 2 ζ)`. -/
theorem Valid.top_hides_bit (valid : 𝓛.Valid ζ δ sampler) (fast : 𝓛.AnswersIn answers)
    (hide : ∀ j < 𝓛.L, Fools Eve (sampler + answers) ε (maskedPair (𝓛.μ (j + 1)) (𝓛.mask (j + 1)))
      ((𝓛.μ (j + 1)).prod (𝓛.μ (j + 1)))) :
    Fools Eve 0 (𝓛.D * (ε + 2 * ζ)) (𝓛.run.stop 1 0) (𝓛.run.stop 0 0) := by
  have oneRound (j : 𝓛.Round) :
      Fools Eve 0 (∑ _ : 𝓛.Child j, (ε + 2 * ζ)) (𝓛.mixedRound j .univ) (𝓛.mixedRound j ∅) := by
    refine .hybrid _ fun u U new => ?_
    rw [mixedRound_eq (insert u U) u, mixedRound_eq U u, ite_eq_left (U.mem_insert_self u), ite_eq_right new,
      Finset.erase_insert new, Finset.erase_eq_of_notMem new]
    refine .bind _ fun c _ => Fools.map (t := answers) (valid.child_looks_fresh j.2 (hide j j.2) u) ?_
    have wiring : IsProj fun q : ((𝓛.X j × 𝓛.Coins j) × 𝓛.X (j + 1)) × (𝓛.Child j → 𝓛.X (j + 1)) =>
        (q.1.1.1, q.1.1.2, update (fun v => if v ∈ U then q.2 v else c.2 v) u q.1.2) := by fun_prop
    exact ((fast j j.2 c.1).comp_proj IsProj.id.fst).share (t := 0) wiring.hasCirc
  rw [valid.stop_top, valid.stop_top]
  simp only [ite_true, zero_ne_one, ite_false]
  exact (Fools.pi oneRound).mono le_rfl (by simp [D, Finset.sum_mul, -smul_add])

end TensorIsomorphism.Ladder
