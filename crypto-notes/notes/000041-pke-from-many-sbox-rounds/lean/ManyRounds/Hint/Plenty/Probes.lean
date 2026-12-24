import ManyRounds.Hint.Plenty.Retention

/-! # Choosing the probes

The candidates for a request in round j are spread in some cell of that round. A spread cell makes all outputs of its
column spread. So every column of round j + 1 has a spread cell, and from round j + 2 on all cells are spread. The
covering lemma then provides the probes. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u} {kept : ℕ → Finset (Word C.K)}

/-- Every round from j on passes the spread of the candidates from a cell γ to the cells β that its column feeds. -/
def Diffuses (kept : ℕ → Finset (Word C.K)) (key : C.Key R) : Prop :=
  ∀ (j i : Fin R) (ρ : Finset (Fin D) × State D C.K) (γ β : Cell D), j.val ≤ i ∧ C.column i γ = β 0 →
    Spread (popularity R D u i) (candidates kept key j ⟨ρ.1, ρ.2⟩) (fun p => key.state i p γ 0) →
    Spread (popularity R D u (i + 1)) (candidates kept key j ⟨ρ.1, ρ.2⟩) fun p => key.state (i + 1) p β 0

variable (large : Large R D u)
include large

theorem pr_not_spread_le {α : Type} {X : Finset α} {x : α → State D C.K} {i : ℕ} {γ β : Cell D}
    (feeds : C.column i γ = β 0) (spread : Spread (popularity R D u i) X fun a => x a γ 0) :
    (unif (Layer D C.K)).pr (fun S => ¬Spread (popularity R D u (i + 1)) X fun a => C.round i S (x a) β 0) ≤
      2 ^ u / 2 ^ seedLength R D u := by
  have order := ordered large
  have floor := mul_le_mul_of_nonneg_right (le_popularity large i) (Nat.cast_nonneg #X)
  have nonneg : 0 ≤ popularity R D u i * #X := le_trans (by positivity) floor
  refine le_trans (Law.pr_mono _ fun S h => ?_) (C.round_spreads X x (m := ⌊popularity R D u i * #X⌋₊) feeds
    (fun σ => Nat.le_floor (Spread.of_comp (f := fun a => x a γ) (fun w => w 0) spread σ))
    (by rw [four_pow, sq]; exact Nat.mul_le_mul (by omega) (by omega)))
  refine (not_forall.1 h).imp fun v hv => lt_of_le_of_lt ?_ (not_le.1 hv)
  have next : popularity R D u (i + 1) * #X = (seedLength R D u : ℝ) ^ 2 * (popularity R D u i * #X) := by
    rw [popularity, popularity, show 2 * (i + 1) + 2 = 2 + (2 * i + 2) by omega, pow_add, mul_div_assoc, mul_assoc]
  have big : (3 : ℝ) ≤ seedLength R D u := by exact_mod_cast (by omega : 3 ≤ seedLength R D u)
  have rounded := mul_le_mul_of_nonneg_left (Nat.floor_le nonneg) (Nat.cast_nonneg (seedLength R D u))
  have square := mul_le_mul_of_nonneg_right
    (show 2 * (seedLength R D u : ℝ) + 1 ≤ (seedLength R D u : ℝ) ^ 2 by nlinarith) nonneg
  have : (2 * (2 * #X / 2 ^ u) : ℝ) = 4 / 2 ^ u * #X := by ring
  rw [next]
  linarith

theorem pr_not_diffuses_le : (unif (C.Key R)).pr (fun key => ¬Diffuses kept key) ≤ 1 / (seedLength R D u : ℝ) ^ 3 := by
  have order := ordered large
  refine le_trans (pr_not_forall_le fun j => pr_not_forall_le fun i => pr_not_forall_le fun ρ => pr_not_forall_le fun γ =>
    pr_not_forall_le (ε := 2 ^ u / 2 ^ seedLength R D u) fun β => ?_) ?_
  · simp only [Classical.not_imp]
    refine pr_and_le _ (by positivity) fun ⟨later, feeds⟩ => pr_layer_le i.2.le fun key => ⟨_,
      pr_and_le _ (by positivity) (pr_not_spread_le large (X := candidates kept key j ⟨ρ.1, ρ.2⟩) (x := key.state i) feeds),
      fun key' layers h => ?_⟩
    rw [← candidates_congr (fun l hl => layers l (by omega)), ← Design.Key.state_congr layers]
    exact h
  · have count : R * (R * (Fintype.card (Finset (Fin D) × State D C.K) * (D ^ 2 * (D ^ 2 * 2 ^ u)))) ≤
        (2 ^ u) ^ (10 * D ^ 2) := by
      have rounds : R ≤ 2 ^ u := by omega
      have cells : D ^ 2 ≤ 2 ^ u := by omega
      refine (Nat.mul_le_mul rounds (Nat.mul_le_mul rounds (Nat.mul_le_mul (card_requests_le large C)
        (Nat.mul_le_mul cells (Nat.mul_le_mul_right _ cells))))).trans
        (le_trans (le_of_eq ?_) (Nat.pow_le_pow_right (by omega) (show 3 * D ^ 2 + 5 ≤ _ by omega)))
      generalize 2 ^ u = h, 3 * D ^ 2 = n
      ring
    refine le_trans (le_of_eq ?_) (union_bound large count)
    rw [Fintype.card_fin, Design.card_cell, div_pow, one_pow]
    push_cast
    ring

theorem spread_two_rounds_later {key : C.Key R} {j i : ℕ} {ρ : Request C} (regular : Regular kept key j)
    (diffuses : Diffuses kept key) (valid : ρ.Valid) (later : j < i) (stage : i < R) (β : Cell D) :
    Spread (popularity R D u R) (candidates kept key j ρ) fun p => key.state (i + 1) p β := by
  let spread (i : ℕ) (γ : Cell D) := Spread (popularity R D u i) (candidates kept key j ρ) fun p => key.state i p γ 0
  have step {i γ β} (later : j ≤ i) (stage : i < R) (feeds : C.column i γ = β 0) : spread i γ → spread (i + 1) β :=
    diffuses ⟨j, by omega⟩ ⟨i, stage⟩ (ρ.columns, ρ.values) γ β ⟨later, feeds⟩
  have some (i) (later : j ≤ i) : i < R → ∃ γ, spread i γ := by
    induction later with
    | refl =>
      obtain ⟨c, _, other⟩ := exists_mem_notMem_of_card_lt_card (s := ρ.columns) (t := univ)
        (by rw [card_univ, Fintype.card_fin]; have := valid.1; have := large.wide; omega)
      exact fun _ => ⟨C.spare j c 0, (regular.spread valid (by rwa [large.column_spare])
        (large.unrestricted_spare j c 0)).mono (le_popularity large j)⟩
    | @step i later ih =>
      intro stage
      obtain ⟨γ, h⟩ := ih (by omega)
      exact ⟨fun _ => C.column i γ, step later (by omega) rfl h⟩
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  obtain ⟨γ, h⟩ := some i (by omega) (by omega)
  have between : spread (i + 1) (C.cell (i + 1) (β 0) 0 (C.column i γ)) :=
    step (by omega) (by omega) (C.cell_apply ..).symm h
  exact Spread.of_comp (fun w : Word C.K => w 0)
    (Spread.mono (step later.le stage (C.column_cell ..) between) (popularity_mono stage))

/-- A uniform probe reaches a uniform entry, whatever the S-boxes are. -/
theorem law_probe (j : ℕ) (S : Layer D C.K) (β : Cell D) :
    (law fun a => C.round j S (C.probe j β a) β) = unif (Word C.K) := by
  let m (s : Fin 2) := C.matrix j (β s) s (β (s + 1)) (C.spare j (β s) 0 0)
  let linear : Word C.K × Word C.K →+ Word C.K :=
    AddMonoidHom.mk' (fun b s => m s * (if β s = β 0 then b.1 else b.2) s) fun b b' => funext fun s => by
      by_cases h : β s = β 0 <;> simp [h, mul_add]
  have onto : Surjective linear := fun w => ⟨(fun s => (m s)⁻¹ * w s, fun s => (m s)⁻¹ * w s), funext fun s => by
    show m s * (ite _ _ _ : Word C.K) s = _
    rw [ite_self]
    exact mul_inv_cancel_left₀ ((C.suitable j (β s) s).entry_ne_zero _ _) _⟩
  rw [← law_of_surjective linear onto,
    ← law_equiv (Equiv.prodCongr (S (C.spare j (β 0) 0)).1 (S (C.spare j (β 1) 0)).1) linear]
  refine law_congr fun a => funext fun s => ?_
  have one : ∀ γ, C.column j γ = β s →
      C.probe j β a γ = (Pi.single (C.spare j (β s) 0) (if β s = β 0 then a.1 else a.2) : State D C.K) γ := by
    intro γ hγ
    have first := large.column_spare (C := C) j (β 0) 0
    have second := large.column_spare (C := C) j (β 1) 0
    have halves : s = 0 ∨ s = 1 := half_eq_or_other 0 s
    simp only [Design.probe, Pi.single, update_apply]
    clear onto linear m
    grind
  show _ = m s * (if β s = β 0 then (S (C.spare j (β 0) 0)).1 a.1 else (S (C.spare j (β 1) 0)).1 a.2) s
  rw [C.round_congr one, C.round_single, ite_eq_left (large.column_spare ..)]
  congr 1
  by_cases h : β s = β 0
  · rw [ite_eq_left h, ite_eq_left h, h]
  · obtain rfl : s = 1 := (half_eq_or_other 0 s).resolve_left fun e => h (congrArg β e)
    rw [ite_eq_right h, ite_eq_right h]

/-- With suitable probes, the candidates are often covered for almost every key that is regular and diffuses. -/
theorem exists_probes (kept : ℕ → Finset (Word C.K)) :
    ∃ probes : ℕ → Finset (Word C.K × Word C.K), (∀ j, #(probes j) ≤ listLength R D u j) ∧
      (unif (C.Key R)).pr (fun key => (∀ j < R, Regular kept key j) ∧ Diffuses kept key ∧ ¬OftenCovered kept probes key) ≤
        R * (1 / (seedLength R D u : ℝ) ^ 3) := by
  -- One list for the candidates of each stage j. It is used in all the later stages.
  have lists (j : Fin R) := exists_short_list large C (j + 1) (J := {p : Fin R × Cell D // j < p.1})
    (g := fun key p a => C.round p.1.1 (key.layer p.1.1) (C.probe p.1.1 p.1.2 a) p.1.2) (card_requests_le large C)
    ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_fin, Design.card_cell]; exact Nat.mul_le_mul_right _ (Nat.le_succ R)))
    (fun _ _ => law_probe large ..) (fun key ρ => candidates kept key j ⟨ρ.1, ρ.2⟩)
    fun key p a => key.state (p.1.1 + 1) a p.1.2
  choose F short covers using lists
  refine ⟨fun i => (univ.filter fun j : Fin R => j.val < i).biUnion F, fun i => ?_,
    le_trans (Law.pr_mono _ fun key ⟨regular, diffuses, seldom⟩ share => seldom fun j stage ρ valid => ?_)
      ((pr_not_forall_le covers).trans (by rw [Fintype.card_fin]))⟩
  · refine (card_biUnion_le_card_mul _ _ (listLength R D u i / (R + 1)) fun j hj => ?_).trans
      (le_trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))) (Nat.mul_div_le _ (R + 1)))
    have longer : listLength R D u (j + 1) ≤ listLength R D u i :=
      Nat.div_le_div_left (Nat.pow_le_pow_left (repeats_antitone (mem_filter.1 hj).2) _) (Nat.pow_pos (repeats_pos ..))
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos R), mul_comm]
    exact (Nat.le_add_right _ _).trans ((short j).trans longer)
  · rw [repeats_eq_pow_succ stage]
    refine share ⟨j, stage⟩ (ρ.columns, ρ.values)
      (fun p => spread_two_rounds_later large (regular j stage) diffuses valid p.2 p.1.1.2 p.1.2) _
      fun p hp reached => mem_filter.2 ⟨hp, fun i later lt β => ?_⟩
    obtain ⟨a, ha, same⟩ := reached ⟨(⟨i, lt⟩, β), later⟩
    exact ⟨a, mem_biUnion.2 ⟨⟨j, stage⟩, mem_filter.2 ⟨mem_univ _, later⟩, ha⟩, same.symm⟩

end ManyRounds.Plenty
