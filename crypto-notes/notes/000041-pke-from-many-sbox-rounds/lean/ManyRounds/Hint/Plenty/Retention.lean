import ManyRounds.Hint.Plenty.Counting

/-! # Choosing the lists on which plaintexts are kept

We go round by round. Among the plaintexts whose special columns are 0, no input of an unrestricted cell is popular, so
some short list keeps a fair share of them. The other cells have so few allowed inputs that we list them all. The
retained states are then dense, and the S-boxes of this round make them equidistributed again. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u R j : ℕ} {C : Design D u} {kept : ℕ → Finset (Word C.K)}

/-- To bound a probability over the key, fix all S-boxes except those of round j. -/
theorem pr_layer_le (round : j ≤ R) {E : C.Key R → Prop} {ε : ℝ}
    (h : ∀ key : C.Key R, ∃ bad : Layer D C.K → Prop, (unif _).pr bad ≤ ε ∧
      ∀ key' : C.Key R, (∀ i < j, key'.layer i = key.layer i) → E key' → bad (key'.layer j)) :
    (unif (C.Key R)).pr E ≤ ε := by
  have lt : j < R + 1 := by omega
  refine (isPart_update (K := fun _ : Fin (R + 1) => Layer D C.K) ⟨j, lt⟩).pr_le fun key => ?_
  obtain ⟨bad, rare, implies⟩ := h key
  refine le_trans (Law.pr_mono _ fun S holds => ?_) rare
  have := implies _ (fun i hi => by
    rw [Design.Key.layer, Design.Key.layer, dite_eq_left (by omega), dite_eq_left (by omega)]
    exact update_of_ne (fun h => Nat.ne_of_lt hi (congrArg Fin.val h)) _ _) holds
  rwa [Design.Key.layer, dite_eq_left lt, update_self] at this

/-- The words with a zero half. -/
def axes (C : Design D u) : Finset (Word C.K) := univ.image fun (p : Fin 2 × C.K) s => if s = p.1 then 0 else p.2

theorem card_axes_le : #(axes C) ≤ 2 * 2 ^ u :=
  card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, C.K.card])

theorem mem_axes {w : Word C.K} {s : Fin 2} (zero : w s = 0) : w ∈ axes C :=
  mem_image.2 ⟨(s, w (s + 1)), mem_univ _, halves_ext s ((ite_eq_left rfl).trans zero.symm) (ite_eq_right (other_half_ne s))⟩

variable (large : Large R D u)
include large

/-- Some list for round j almost always keeps enough plaintexts. -/
theorem exists_list_that_keeps (kept : ℕ → Finset (Word C.K)) (j : ℕ) : ∃ list, #list ≤ listLength R D u j ∧
    (unif (C.Key R)).pr (fun key => Regular kept key j ∧ ¬KeepsEnough (update kept j list) key j) ≤
      1 / (seedLength R D u : ℝ) ^ 3 := by
  obtain ⟨F, short, covers⟩ := exists_short_list large C j (ι := Unit)
    (J := {β : Cell D // ¬Special (C.column j β) ∧ Unrestricted β}) (g := fun _ _ w => w)
    (Fintype.card_unit.trans_le (Nat.pow_pos (Nat.two_pow_pos u)))
    ((Fintype.card_subtype_le _).trans (Design.card_cell.trans_le (ordered large).2.1))
    (fun _ _ => law_id) (fun key _ => candidates kept key j (specialRequest C)) fun key β p => key.state j p β
  refine ⟨F ∪ axes C, (card_union_le _ _).trans
    ((Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos R)) card_axes_le).trans short),
    le_trans (Law.pr_mono _ fun key ⟨regular, few⟩ share => few ?_) covers⟩
  have same : alive (update kept j (F ∪ axes C)) key j = alive kept key j :=
    alive_congr (fun i hi => update_of_ne (Nat.ne_of_lt hi) _ _) fun _ _ => rfl
  have enough := share () (fun β => Spread.of_comp (fun w : Word C.K => w 0)
    ((regular.spread valid_specialRequest (β.2.1 ∘ mem_specialRequest.1) β.2.2).mono (le_popularity large R)))
    (alive (update kept j (F ∪ axes C)) key (j + 1)) fun p hp listed => by
      obtain ⟨live, meets⟩ := mem_candidates.1 hp
      have zero {β} (special : Special (C.column j β)) : key.state j p β = 0 := meets β (mem_specialRequest.2 special)
      refine mem_alive.2 (alive_succ.2 ⟨mem_alive.1 (same ▸ mem_alive.2 live), fun β => ⟨?_, zero⟩⟩)
      rw [update_self, mem_union]
      by_cases special : Special (C.column j β)
      · exact .inr (mem_axes (congrFun (zero special) 0))
      by_cases restricted : ∃ s, Special (β s)
      · exact .inr (mem_axes (live.allowed β _ restricted.choose_spec))
      · obtain ⟨w, hw, rfl⟩ := listed ⟨β, special, not_exists.1 restricted⟩
        exact .inl hw
  refine le_trans (card_le_card fun p hp => ?_) ((Nat.le_mul_of_pos_left _ (seedLength_pos R D u)).trans
    (enough.trans (Nat.mul_le_mul_right _ (repeats_pow_le j (by omega)))))
  rwa [mem_candidates, ← mem_alive, same, mem_alive, ← mem_candidates] at hp

/-- If enough plaintexts are kept, then the invariant almost always survives the round. -/
theorem pr_irregular_le (stage : j < R) :
    (unif (C.Key R)).pr (fun key => Regular kept key j ∧ KeepsEnough kept key j ∧ ¬Regular kept key (j + 1)) ≤
      1 / (seedLength R D u : ℝ) ^ 3 := by
  have order := ordered large
  have constant {n : ℕ} (h : n ≤ gap R D) : 2 ^ n ≤ seedLength R D u :=
    (Nat.pow_le_pow_right two_pos (h.trans (Nat.le_self_pow (by decide) _))).trans large.constants
  have long : 5 ^ D ^ 2 ≤ 4 ^ u :=
    calc _ ≤ (2 ^ 3) ^ D ^ 2 := Nat.pow_le_pow_left (by decide) _
      _ ≤ 2 ^ u := by rw [← pow_mul]; exact (constant (by omega)).trans (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by decide) u
  have rare : (2 : ℝ) ^ (D ^ 2 * 2 + 1) / 2 ^ u ≤ 1 / (seedLength R D u : ℝ) ^ 3 := by
    have pos := seedLength_pos R D u
    have : 2 ^ (D ^ 2 * 2 + 1) * seedLength R D u ^ 3 ≤ 2 ^ u :=
      (Nat.mul_le_mul_right _ (constant (by omega))).trans ((pow_succ' _ _).ge.trans (seedLength_pow_le (by decide)))
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast this
  refine pr_layer_le stage.le fun key => ⟨fun S => (Dense C j (alive kept key (j + 1)) (key.state j) ∧
    0 < #(alive kept key (j + 1))) ∧ ¬Equidistributed (12 * (R + 1) + 4) (alive kept key (j + 1))
      fun p => C.round j S (key.state j p), ?_, fun key' layers ⟨regular, keeps, irregular⟩ => ?_⟩
  · exact pr_and_le _ (by positivity) fun h => (round_equidistributes (by omega) long h.1 h.2).trans rare
  have many := regular.many_retained large.u_pos keeps
  have same : alive kept key' (j + 1) = alive kept key (j + 1) := by
    ext p
    rw [mem_alive, mem_alive, alive_succ, alive_succ, ← mem_alive, ← mem_alive, alive_congr (fun _ _ => rfl) layers,
      Design.Key.state_congr layers]
  rw [← same, ← Design.Key.state_congr layers]
  exact ⟨⟨regular.dense large stage keeps, Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le many)⟩,
    fun even => irregular ⟨even, many⟩⟩

/-- With suitable lists, the invariant holds in the first j + 1 rounds for almost every key. -/
theorem exists_kept (C : Design D u) : ∀ j ≤ R, ∃ kept : ℕ → Finset (Word C.K), (∀ i, #(kept i) ≤ listLength R D u i) ∧
    (unif (C.Key R)).pr (fun key => ¬∀ i ≤ j, Regular kept key i) ≤ 2 * j * (1 / (seedLength R D u : ℝ) ^ 3)
  | 0, _ => ⟨fun _ => ∅, fun _ => by simp, by
    rw [Law.pr_eq]
    exact Law.ex_le_const _ fun key => by rw [ite_eq_right (by simpa using regular_zero)]; positivity⟩
  | j + 1, stage => by
    obtain ⟨kept, short, earlier⟩ := exists_kept C j (by omega)
    obtain ⟨list, fits, keeps⟩ := exists_list_that_keeps large kept j
    have survives := pr_irregular_le large (kept := update kept j list) stage
    have unchanged {key : C.Key R} {i} (le : i ≤ j) (h : Regular kept key i) : Regular (update kept j list) key i := by
      have same : alive (update kept j list) key i = alive kept key i :=
        alive_congr (fun l hl => update_of_ne (by omega) _ _) fun _ _ => rfl
      exact ⟨same ▸ h.even, same ▸ h.many⟩
    refine ⟨update kept j list, fun i => ?_, le_trans (Law.pr_mono _ fun key bad => ?_)
      ((pr_or_le earlier (pr_or_le keeps survives)).trans_eq (by push_cast; ring))⟩
    · by_cases h : i = j
      · rwa [h, update_self]
      · rw [update_of_ne h]; exact short i
    · by_contra good
      simp only [not_or, not_and, not_not] at good
      refine bad fun i hi => ?_
      obtain lt | rfl := Nat.lt_or_eq_of_le hi
      · exact unchanged (by omega) (good.1 i (by omega))
      · exact good.2.2 (unchanged le_rfl (good.1 j le_rfl)) (good.2.1 (good.1 j le_rfl))

end ManyRounds.Plenty
