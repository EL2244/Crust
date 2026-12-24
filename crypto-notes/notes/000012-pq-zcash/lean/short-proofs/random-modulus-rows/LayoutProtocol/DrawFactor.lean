import LayoutProtocol.UniformProbability
import LayoutProtocol.ArithmetisationDefs
/-! The factor of a draw on words. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {St Pt Wd : Type} [Fintype St] [Fintype Pt] [Fintype Wd]

lemma Pr_and {α β : Type} [Fintype α] [Fintype β] {E : α × β → Prop} {A : α → Prop} {p : ℝ} (hp : 0 ≤ p)
    (h1 : ∀ a b, E (a, b) → A a) (h2 : ∀ a, A a → Pr (fun b => E (a, b)) ≤ p) : Pr E ≤ Pr A * p := by
  simpa using Pr_prod_le (E := E) (Bad := A) hp le_rfl h2 fun a ha => (Pr_false fun b h => ha (h1 a b h)).le

theorem near_id {α : Type} [Fintype α] : Near (id : α → α) 1 := fun a => by
  have := Pr_le_of_card (E := fun o : α => id o = a) (n := 1) (card_le_one.2 fun x hx y hy =>
    (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  simpa using this

theorem near_mono {Ω α : Type} [Fintype Ω] [Fintype α] {draw : Ω → α} {f f' : ℝ} (h : Near draw f)
    (hf : f ≤ f') : Near draw f' := fun a => (h a).trans (by gcongr)

variable {step : List St → Wd → St} {f : ℝ}
lemma chosen_len : ∀ u (w : Fin u → Wd), (chosen step u w).length = u
  | 0, _ => rfl
  | u + 1, w => by simp [chosen, chosen_len u]
lemma chosen_nodup (h : Picks step f) : ∀ u ≤ Fintype.card St, ∀ w, (chosen step u w).Nodup
  | 0, _, _ => List.nodup_nil
  | u + 1, hu, w => by
    have := chosen_nodup h u (by omega) (Fin.tail w)
    exact List.nodup_cons.2 ⟨(h _ this (by rw [chosen_len]; omega)).1 _, this⟩

lemma chosen_pr (h0 : 0 ≤ f) (h : Picks step f) : ∀ u ≤ Fintype.card St, ∀ T : Finset St, #T = u →
    Pr (fun w => (chosen step u w).toFinset = T) ≤ f ^ u / (Fintype.card St).choose u
  | 0, _, _, _ => by simpa using Pr_le_one _
  | u + 1, hu, T, hT => by
    rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Wd))]
    refine (union_le T (fun a (ω : (Fin u → Wd) × Wd) => (chosen step u ω.1).toFinset = T.erase a ∧
      step (chosen step u ω.1) ω.2 = a) (c := fun _ => f ^ u / (Fintype.card St).choose u *
        (f / (Fintype.card St - u : ℕ))) (fun a ha => ?_) fun ω e => ?_).trans_eq ?_
    · refine (Pr_and (A := fun w => (chosen step u w).toFinset = T.erase a) (p := f / (Fintype.card St - u : ℕ))
        (by positivity) (fun _ _ e => e.1) fun w _ => (Pr_mono fun _ e => e.2).trans ?_).trans
        (mul_le_mul_of_nonneg_right (chosen_pr h0 h u (by omega) _ (by rw [card_erase_of_mem ha]; omega))
          (by positivity))
      have := (h _ (chosen_nodup h u (by omega) w) (by rw [chosen_len]; omega)).2 a
      rwa [chosen_len] at this
    · have e' : insert (step (chosen step u ω.1) ω.2) (chosen step u ω.1).toFinset = T := by
        simpa [chosen, Fin.consEquiv] using e
      have n := (h _ (chosen_nodup h u (by omega) ω.1) (by rw [chosen_len]; omega)).1 ω.2
      exact ⟨_, e' ▸ mem_insert_self _ _, by rw [← e', erase_insert (by simpa using n)], rfl⟩
    · have e : ((Fintype.card St).choose (u + 1) * (u + 1) : ℝ) =
          (Fintype.card St).choose u * (Fintype.card St - u : ℕ) := by
        exact_mod_cast Nat.choose_succ_right_eq _ u
      rw [sum_const, hT, nsmul_eq_mul, div_mul_div_comm, ← e, pow_succ]
      push_cast
      rw [← mul_div_assoc, mul_comm ((u : ℝ) + 1), mul_div_mul_right _ _ (by positivity)]

theorem draw_near (h0 : 0 ≤ f) (h : Picks step f) {u t : ℕ}
    (hu : u + t = Fintype.card St) : ∃ draw : (Fin u → Wd) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen step u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (f ^ u) := by
  refine ⟨fun ω => (⟨(chosen step u ω.1).toFinsetᶜ, by
    rw [card_compl, List.toFinset_card_of_nodup (chosen_nodup h u (by omega) _), chosen_len]; omega⟩, ω.2),
    fun _ => ⟨rfl, rfl⟩, fun c => ?_⟩
  refine (Pr_and (A := fun w => (chosen step u w).toFinset = c.1.1ᶜ) (p := 1 / Fintype.card (St → Pt))
    (by positivity) (fun a b e => by rw [← e]; simp) fun a _ =>
      (Pr_mono fun b e => by rw [← e]; rfl).trans (near_id c.2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (chosen_pr h0 h u (by omega) _ (by rw [card_compl, c.1.2]; omega))
    (by positivity)).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_finset_len, Nat.choose_symm_of_eq_add hu.symm, div_mul_div_comm, mul_one,
    Nat.cast_mul]

lemma picks_gen {en : List St → ℕ → St} (h : Lists en) {N : ℕ} (hN : 0 < N) (red : ℕ → ℕ → ℕ)
    (h1 : ∀ m > 0, ∀ w < N, red m w < m) (h2 : ∀ m > 0, ∀ i, #{w : Fin N | red m w = i} ≤ N / m + 1) :
    Picks (fun h (w : Fin N) => en h (red (Fintype.card St - h.length) w)) (1 + Fintype.card St / N) := by
  intro l hl hc
  obtain ⟨e1, e2⟩ := h l hl
  set m := Fintype.card St - l.length with hm
  have m0 : 0 < m := by omega
  refine ⟨fun w => e2 _ (h1 m m0 w w.2), fun a => ?_⟩
  by_cases ex : ∃ w : Fin N, en l (red m w) = a
  swap
  · rw [Pr_false fun w e => ex ⟨w, e⟩]; positivity
  obtain ⟨w₀, rfl⟩ := ex
  refine ((Pr_mono (F := fun w : Fin N => red m w = red m w₀) fun w e =>
    e1 (h1 m m0 w w.2) (h1 m m0 w₀ w₀.2) e).trans (Pr_le_of_card (n := N / m + 1) (by convert h2 m m0 _))).trans ?_
  have a1 : (0 : ℝ) < N := by exact_mod_cast hN
  have a2 : (0 : ℝ) < m := by exact_mod_cast m0
  have a3 : ((N / m + 1 : ℕ) : ℝ) * m ≤ N + Fintype.card St := by
    have := Nat.div_mul_le_self N m
    exact_mod_cast (by rw [add_mul]; omega : (N / m + 1) * m ≤ N + Fintype.card St)
  rw [Fintype.card_fin, div_le_div_iff₀ a1 a2, add_mul, one_mul, div_mul_cancel₀ _ a1.ne']
  exact a3

theorem picks_mod {en : List St → ℕ → St} (h : Lists en) {N : ℕ} (hN : 0 < N) :
    Picks (fun h (w : Fin N) => en h (w % (Fintype.card St - h.length))) (1 + Fintype.card St / N) :=
  picks_gen h hN (fun m w => w % m) (fun m hm w _ => Nat.mod_lt _ hm) fun m hm i => by
    refine (card_le_card_of_injOn (t := range (N / m + 1)) (fun w : Fin N => (w : ℕ) / m) (fun w _ => ?_)
      fun a ha b hb e => Fin.ext ?_).trans (card_range _).le
    · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right w.2.le)))
    · have e : a / m = b / m := e
      rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, e, (mem_filter.1 ha).2, (mem_filter.1 hb).2]

theorem picks_shift {en : List St → ℕ → St} (h : Lists en) {N : ℕ} (hN : 0 < N) :
    Picks (fun h (w : Fin N) => en h (w * (Fintype.card St - h.length) / N)) (1 + Fintype.card St / N) :=
  picks_gen h hN (fun m w => w * m / N) (fun m hm w hw => (Nat.div_lt_iff_lt_mul hN).2 (by
    rw [mul_comm m]; exact Nat.mul_lt_mul_of_pos_right hw hm)) fun m hm i => by
    have b : ∀ w : Fin N, w * m / N = i → i * N ≤ w * m ∧ w * m < i * N + N := fun w e => by
      subst e
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hN⟩
    refine (card_le_card_of_injOn (t := range (N / m + 1)) (fun w : Fin N => ((w : ℕ) * m - i * N) / m) (fun w hw => ?_)
      fun x hx y hy e => Fin.ext ?_).trans (card_range _).le
    · have := b w (mem_filter.1 hw).2
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
    · have e : (x * m - i * N) / m = (y * m - i * N) / m := e
      have k : ∀ x y : ℕ, i * N ≤ x * m → x < y → (x * m - i * N) / m < (y * m - i * N) / m := fun x y a c => by
        have : (x + 1) * m ≤ y * m := Nat.mul_le_mul_right _ c
        rw [add_mul] at this
        rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ hm]
        exact Nat.div_le_div_right (by omega)
      have := k x y (b x (mem_filter.1 hx).2).1
      have := k y x (b y (mem_filter.1 hy).2).1
      omega

theorem lists_exist [Nonempty St] : ∃ en : List St → ℕ → St, Lists en := by
  inhabit St
  refine ⟨fun h i => (h.toFinsetᶜ).toList.getD i default, fun h hn => ?_⟩
  have e : (h.toFinsetᶜ).toList.length = Fintype.card St - h.length := by
    rw [length_toList, card_compl, List.toFinset_card_of_nodup hn]
  rw [← e]
  refine ⟨fun i hi j hj q => ?_, fun i hi => ?_⟩
  · simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at q
    exact (List.Nodup.getElem_inj_iff (nodup_toList _)).1 q
  · have := List.getElem_mem hi
    rw [mem_toList, mem_compl, List.mem_toFinset] at this
    simpa only [List.getD_eq_getElem _ _ hi] using this

theorem draw_factor {n u : ℕ} (hn : n ≤ 128) (hu : u ≤ 63) :
    (1 + n / (2 ^ 32 : ℕ) : ℝ) ^ u ≤ 1 + 1 / 2 ^ 19 := by
  have : (n : ℝ) ≤ 128 := by exact_mod_cast hn
  calc _ ≤ (1 + 128 / (2 ^ 32 : ℕ) : ℝ) ^ u := by gcongr
    _ ≤ (1 + 128 / (2 ^ 32 : ℕ) : ℝ) ^ 63 := pow_le_pow_right₀ (by norm_num) hu
    _ ≤ _ := by norm_num
theorem draw_words {en : List St → ℕ → St} (h : Lists en) (hn : Fintype.card St ≤ 128) {u t : ℕ} (hu : u ≤ 63)
    (ht : u + t = Fintype.card St) : ∃ draw : (Fin u → Fin (2 ^ 32)) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen (fun h (w : Fin (2 ^ 32)) => en h (w % (Fintype.card St - h.length)))
        u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (1 + 1 / 2 ^ 19) :=
  let ⟨d, a, b⟩ := draw_near (Pt := Pt) (by positivity) (picks_mod h (N := 2 ^ 32) (by positivity)) ht
  ⟨d, a, near_mono b (draw_factor hn hu)⟩

theorem draw_words_shift {en : List St → ℕ → St} (h : Lists en) (hn : Fintype.card St ≤ 128) {u t : ℕ} (hu : u ≤ 63)
    (ht : u + t = Fintype.card St) : ∃ draw : (Fin u → Fin (2 ^ 32)) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen (fun h (w : Fin (2 ^ 32)) => en h (w * (Fintype.card St - h.length) / 2 ^ 32))
        u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (1 + 1 / 2 ^ 19) :=
  let ⟨d, a, b⟩ := draw_near (Pt := Pt) (by positivity) (picks_shift h (N := 2 ^ 32) (by positivity)) ht
  ⟨d, a, near_mono b (draw_factor hn hu)⟩
end ClaimLayer.LayerProofs
