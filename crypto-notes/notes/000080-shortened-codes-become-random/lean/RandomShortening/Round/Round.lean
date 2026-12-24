import RandomShortening.Round.Types
import RandomShortening.Tower.Impossible

/-!
# One round (Lemma 10.1)

If the value of a state could not be lowered, some type would be hard. It would be linked to a hard type lower down, that
one to another, and so on. After `m` links we would have a crowded tower, and there is none.
-/

noncomputable section

namespace RandomShortening

open Module

variable {F : Type} [Field F] {p : Params F} {𝔅 : CodeClass F} {K e : ℕ} {σ f : ℝ}

/-- What one round gains. -/
def Params.gain (p : Params F) (f : ℝ) : ℝ := f / p.ℓ ^ 4

omit [Field F] in
/-- The losses of a round are below its gain. And there is a rate `s` so small that all the stages together cost less than
the value, yet so large that a tower which falls short only by twice the gain is crowded. -/
theorem Params.schedule (p : Params F) (hf : p.g / 2 ≤ f) :
    0 ≤ p.loss f ∧ (p.m + 1) * p.loss f ≤ p.gain f ∧
      ∃ s : ℝ, 0 ≤ s ∧ 400 * p.ℓ * (s + 7) ≤ f - 2 * p.gain f ∧ 10 ^ 4 * p.m ^ 2 * (2 * p.gain f + 14) ≤ s := by
  obtain ⟨large, ℓ_le, -⟩ := p.sizes_real
  have le_g : (p.κ + p.a : ℝ) * p.ℓ ^ 6 ≤ p.g := by exact_mod_cast p.le_g
  simp only [Params.loss, Params.gain, Params.m, Nat.cast_add, Nat.cast_ofNat]
  generalize (p.ℓ : ℝ) = ℓ at *
  have pos : 0 < ℓ := by linarith
  -- Measure the value in units of `ℓ⁶`, so that everything is a polynomial in `ℓ`.
  obtain ⟨u, rfl⟩ : ∃ u, f = u * ℓ ^ 6 := ⟨f / ℓ ^ 6, by field_simp⟩
  have : (28 : ℝ) ≤ p.κ + p.a := by linarith [p.a.cast_nonneg (α := ℝ)]
  have hu : 14 ≤ u :=
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right this (pow_pos pos 6).le]) (pow_pos pos 6)
  have step (c : ℕ) : 10 ^ 10 * (ℓ ^ c * u) ≤ ℓ * (ℓ ^ c * u) :=
    mul_le_mul_of_nonneg_right large (mul_nonneg (pow_pos pos c).le (by linarith))
  have loss : 7 + 100 * (u * ℓ ^ 6 + p.g) / ℓ ^ 6 ≤ 301 * u := by
    have : 100 * (u * ℓ ^ 6 + p.g) / ℓ ^ 6 ≤ 300 * u := (div_le_iff₀ (pow_pos pos 6)).2 (by linarith)
    linarith
  have u_pos : 0 < u := by linarith
  rw [show u * ℓ ^ 6 / ℓ ^ 4 = ℓ ^ 2 * u by field_simp]
  refine ⟨by positivity, ?_, ℓ ^ 5 * u / 1000, by positivity, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left loss (by linarith : 0 ≤ ℓ + 4 + 1), step 0, step 1]
  · linarith [step 0, step 1, step 2, step 3, step 4, step 5, mul_le_mul_of_nonneg_left hu pos.le]
  · linarith [step 0, step 1, step 2, step 3, step 4, mul_le_mul_of_nonneg_left hu (sq_nonneg (ℓ + 4))]

theorem Linked.mono {k : ℕ} {h h' s : ℝ} {𝓕 : Set (Law (Fin K → F))} {𝓕' : Set (Law (Fin k → F))}
    (linked : Linked p h s 𝓕 𝓕') (le : h' ≤ h) : Linked p h' s 𝓕 𝓕' :=
  linked.imp fun _ => And.imp_left fun spread => { spread with
    modulo_small := fun ψ₀ U hU => (spread.modulo_small ψ₀ U hU).trans' (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right le K.cast_nonneg)) (Nat.cast_nonneg _)) }

theorem State.mono {f' : ℝ} (S : State p 𝔅 σ e f) (le : f ≤ f') : State p 𝔅 σ e f' :=
  { S with advice := fun K hK => (S.advice K hK).weaken fun _ _ _ fits => ⟨fits.hasList, fits.predicts.mono le_rfl le⟩ }

variable [Finite F]

/-- **The growth cannot stall for `m` successive runs.** A type that has room for `m` runs below it is not hard. -/
theorem State.not_hard (S : State p 𝔅 σ e f) (B : Book p 𝔅 e f) (hf : f ∈ Set.Icc (p.g / 2 : ℝ) p.D) (hK : K ≤ 2 ^ p.κ)
    (room : e * p.D ^ 100 * p.D ^ (135 * p.m) ≤ K) {ν₀ : Law (Fin K → F)} (h₀ : ν₀ ∈ 𝔅 K) :
    ¬Hard p (f - 2 * p.gain f + p.m * p.loss f) (B.type p.m ν₀) := by
  intro hard
  obtain ⟨loss_nonneg, losses, s, s_nonneg, stages, crowded⟩ := p.schedule hf.1
  have gain_nonneg : 0 ≤ p.gain f := le_trans (by positivity) losses
  -- A hard type with room for `d` more runs.
  let HardAt (d : ℕ) (c : Σ K, Law (Fin K → F)) := e * p.D ^ 100 * p.D ^ (135 * d) ≤ c.1 ∧ c.1 ≤ 2 ^ p.κ ∧ c.2 ∈ 𝔅 c.1 ∧
    Hard p (f - 2 * p.gain f + d * p.loss f) (B.type d c.2)
  have link (j : ℕ) (c) (hj : j < p.m) (hc : HardAt (p.m - j) c) : ∃ c', HardAt (p.m - (j + 1)) c' ∧ c'.1 ≤ c.1 ∧
      Linked p (f - 2 * p.gain f) s (B.type (p.m - j) c.2) (B.type (p.m - (j + 1)) c'.2) := by
    rw [show p.m - j = p.m - (j + 1) + 1 by omega] at hc ⊢
    have hd : ((p.m - (j + 1) : ℕ) : ℝ) ≤ p.m := Nat.cast_le.2 (Nat.sub_le _ _)
    generalize p.m - (j + 1) = d at hc hd ⊢
    obtain ⟨room, top, -, hard⟩ := hc
    have spent := mul_nonneg d.cast_nonneg loss_nonneg
    obtain ⟨k, room', hk, _, ⟨ν₁, h₁, rfl⟩, hard', linked⟩ := S.exists_link (h := f - 2 * p.gain f + d * p.loss f)
      (b := e * p.D ^ 100 * p.D ^ (135 * d)) (𝓕 := B.type (d + 1) c.2)
      top (le_of_eq_of_le (by ring) room) (p.le_of_gap le_rfl)
      (by linarith [hf.2, mul_le_mul_of_nonneg_right hd loss_nonneg]) s_nonneg (by linarith) (fun k => B.type d '' 𝔅 k)
      (fun k hb hk => B.canName_type (Nat.cast_le.1 hd) (p.pow_le_of_gap 55 S.one_le (p.le_of_gap hb)) (hk.trans top))
      (Set.sep_subset _ _) (by rwa [Nat.cast_succ, add_one_mul, ← add_assoc] at hard)
    exact ⟨⟨k, ν₁⟩, ⟨room', hk.trans top, h₁, hard'⟩, hk, linked.mono (by linarith)⟩
  choose! next stays descends linked using link
  let c (j : ℕ) : Σ K, Law (Fin K → F) := j.rec ⟨K, ν₀⟩ next
  have chain (j : ℕ) (hj : j ≤ p.m) : HardAt (p.m - j) (c j) := by
    induction j with
    | zero => exact ⟨room, hK, h₀, hard⟩
    | succ j ih => exact stays j (c j) hj (ih (Nat.le_of_lt hj))
  have large (j : ℕ) (hj : j ≤ p.m) : e * p.D ^ 100 ≤ (c j).1 := p.le_of_gap (chain j hj).1
  obtain ⟨T, dim⟩ := B.exists_tower S.persistent (fun j => (c j).1) (fun j => (c j).2)
    (fun j hj => p.pow_le_of_gap 53 S.one_le (large j hj)) (fun j hj => (chain j hj).2.1) (fun j hj => (chain j hj).2.2.1)
    (fun j hj => descends j _ hj (chain j hj.le)) fun j hj => linked j _ hj (chain j hj.le)
  linarith [T.not_crowded S.one_le (dim ▸ large) (by linarith) (by linarith [hf.2, p.D_large_real])]

/-- **Lemma 10.1.** The value of a state can be lowered by a fraction `1 / ℓ⁴`, at the price of multiplying the excess by
`D ^ O(m)`. -/
theorem State.round (S : State p 𝔅 σ e f) (hf : f ∈ Set.Icc (p.g / 2 : ℝ) p.D) (cheap : σ + p.D ^ 13 ≤ p.D ^ 15) :
    State p 𝔅 (σ + p.D ^ 13) (e * p.D ^ (135 * p.m + 230)) (f - p.gain f) := by
  obtain ⟨B⟩ := S.nonempty_book
  obtain ⟨loss_nonneg, losses, s, s_nonneg, stages, -⟩ := p.schedule hf.1
  have : 0 ≤ f - 2 * p.gain f := le_trans (by positivity) stages
  have := mul_nonneg p.m.cast_nonneg loss_nonneg
  refine ⟨S.persistent, S.one_le.trans (p.le_of_gap le_rfl), cheap, fun K hK => ?_⟩
  rcases le_or_gt K (e * p.D ^ (135 * p.m + 230)) with small | large
  · -- Up to the new excess, divide by everything.
    refine ((S.advice K hK).mono ?_).map (fun Y => ⟨Y.list, ⊤, Law.pure 0⟩) fun ν _ _ fits =>
      ⟨fits.hasList, predicts_top p ν (by simpa) (by linarith)⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) K.cast_nonneg
  -- Above it, every code reaches a dimension `k` in which no type is hard.
  obtain ⟨k, hk⟩ : ∃ k, k = e * p.D ^ 100 * p.D ^ (135 * p.m) := ⟨_, rfl⟩
  have below : k * p.D ^ 130 ≤ e * p.D ^ (135 * p.m + 230) := le_of_eq (by rw [hk]; ring)
  have run : LongRun p e K k := ⟨hK, below.trans large.le, p.le_of_gap hk.ge⟩
  have top := (p.le_of_gap run.long).trans hK
  obtain ⟨types, few, cover, -⟩ := (B.canName_type le_rfl (p.pow_le_of_gap 55 S.one_le run.bottom) top).exists_few
  refine ((S.of_easy_types (h := f - 2 * p.gain f + p.m * p.loss f) run ⟨by linarith, by linarith [hf.2]⟩ few).weaken
    fun _ _ _ fits => ⟨fits.hasList, fits.predicts.mono (p.le_of_gap below) (by linarith)⟩).subset fun ν hν => ⟨hν, ?_⟩
  have survives := S.persistent.survives (p.N_le_D.trans (by simpa using p.pow_le_of_gap 1 S.one_le run.bottom))
    ((p.le_of_gap below).trans_lt large) hK ν hν
  refine (pow_le_of_le_one p.chance_pos.le (survives.trans (Law.pr_le_one _ _)) (by decide)).trans
    (survives.trans (runPr_mono fun ψ _ kept => ⟨kept, ?_⟩))
  obtain ⟨_, type, ⟨ν₀, h₀, rfl⟩, mem⟩ := cover _ kept
  exact ⟨_, type, mem, S.not_hard B hf top hk.ge h₀⟩

end RandomShortening
