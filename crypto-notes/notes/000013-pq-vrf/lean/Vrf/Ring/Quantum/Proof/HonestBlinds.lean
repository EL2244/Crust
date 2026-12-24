import Vrf.Ring.Quantum.Proof.HonestHops
/-! # Part 3: from the teller's ideal world to the simulator's game -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open Quantum (Tabled)
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y α τ : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) [Fintype K] [Nonempty K]
  (P : Fake S U τ) (ω : W.Ω) (pk : Fin U → V) (t₀ : τ)
abbrev middle (f : Fin U × X → V) (y : Fin U × X → Y) (b : X × V → Y) := model L P ω pk f y (written f y b)
def Guesses (g : Fin U × X → V) (c : L.Call' Y U) (s : Mid U X τ) : Prop :=
  ∃ a, c = .inl (.inr a) ∧ ∃ i, (i, a.1) ∉ s.2.1 ∧ g (i, a.1) = a.2
variable [Fintype X] [Fintype V] [Nonempty V]
theorem guesses_rare (t : Fin U × X → V) (c : L.Call' Y U) (s : Mid U X τ) :
    mean (unif (Fin U × X → V)) (fun g => ind (Guesses L (merge {e | e ∈ s.2.1} t g) c s)) ≤ U / Fintype.card V := by
  by_cases n : ∃ a, c = .inl (.inr a)
  · obtain ⟨a, rfl⟩ := n
    refine le_trans (mean_ind_mono (E' := fun g => ∃ i ∈ Finset.univ, (i, a.1) ∉ s.2.1 ∧ merge {e | e ∈ s.2.1} t g (i, a.1) = a.2) _
      fun g _ ⟨a', h, i, hi⟩ => by cases h; exact ⟨i, Finset.mem_univ i, hi⟩) ((mean_ind_exists_le ..).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞) / Fintype.card V) fun i _ => ?_).trans (by simp [div_eq_mul_inv])
    by_cases h : (i, a.1) ∈ s.2.1
    · simp [h, ind]
    · simpa [h] using fresh_hit (S := {e | e ∈ s.2.1}) h t (fun _ => {a.2}) 1 (by simp) fun _ _ => rfl
  · exact (mean_le _ fun g _ => (ind_neg fun ⟨a, h, _⟩ => n ⟨a, h⟩).le).trans zero_le
omit [Fintype X] [Fintype V] [Nonempty V] in
theorem middle_loc (y b) (t t' : Fin U × X → V) (c : L.Call' Y U) (s : Mid U X τ) (h : ∀ e ∈ {e | e ∈ shown L pk c s}, t e = t' e) :
    middle L P ω pk t y b c s = middle L P ω pk t' y b c s := model_congr pk c s (fun a _ => by
  rw [written, written, find?_congr' fun e he => by rw [h e (sub_shown pk c s he)]]) (fun _ _ => rfl) h
variable (p : Prog _ (L.Reply (Y := Y) (U := U)) Prop) {q d h n : ℕ}
theorem ideal_middle (hq : Counted Sum.isLeft onOut 1 q d h p) (hn : Law.Calls (!·.isLeft) p n) (y : Fin U × X → Y) (b : X × V → Y) :
    let I := mean (unif (Fin U × X → V)) fun f => let H := patch (fun e => (e.2, f e)) y b
      yes L (model L P ω pk f (fun e => H (e.2, f e)) fun _ => H) p ([], [], t₀)
    let C := mean (unif (Fin U × X → V)) fun f => yes L (middle L P ω pk f y b) p ([], [], t₀)
    let δ : ℝ≥0∞ := .ofReal √(Core.work q d h * (U / Fintype.card V)) + n * (U / Fintype.card V)
    I ≤ C + δ ∧ C ≤ I + δ := by
  intro I C δ
  have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have sub (c : L.Call' Y U) (s : Mid U X τ) : {e | e ∈ s.2.1} ⊆ {e | e ∈ shown L pk c s} := sub_shown pk c s
  have next (t : Fin U × X → V) (c s) : ∀ r ∈ (middle L P ω pk t y b c s).support, {e | e ∈ r.2.2.1} = {e | e ∈ shown L pk c s} :=
    fun r hr => by rw [(model_next pk c s r hr).2]
  have := hide_family (unif (Fin U × X → V)) (([], [], t₀) : Mid U X τ)
    (fun | true, f => let H := patch (fun e => (e.2, f e)) y b; model L P ω pk f (fun e => H (e.2, f e)) fun _ => H
         | false, f => middle L P ω pk f y b) (a := Sum.isLeft) (o := onOut)
    (by rintro (_ | _) f <;> exact model_still pk) (Clear others) (Guesses L) (Meets L others) (fun _ => by simp [Clear])
    (by rintro f (((z | z) | a) | c) s h h'; exacts [rfl, rfl, (h' rfl).elim, (nomatch h)])
    (fun f c s i n => model_congr pk c s ?_ (fun e he => ?_) fun _ _ => rfl)
    (fun f c s i n => clear_next pk c s i fun m => n ⟨by simp [meets_right m], m⟩) (ε := U / Fintype.card V) (by positivity)
    (fun Q => ?_) hq
  · refine this.imp (·.trans ?_) (·.trans ?_) <;> refine add_le_add le_rfl (add_le_add le_rfl ?_) <;>
    simpa only [List.not_mem_nil, Set.setOf_false, merge_empty] using ever_hidden (fun f => middle L P ω pk f y b) _ _ sub
      (middle_loc L P ω pk y b) next (fun f c s => ¬ c.isLeft ∧ Meets L others f c s) (!·.isLeft) (U / Fintype.card V) (fun t c s =>
        (mean_ind_mono _ fun _ _ => And.right).trans (meets_rare others_card others_congr _ t c s fun _ h => .inr h)) p n ([], [], t₀)
      (fun _ => Classical.arbitrary V) hn
  · rintro a rfl
    rcases e : s.2.1.find? fun e => (e.2, f e) = a with _ | e'
    · rw [written, e]; refine dif_neg ?_
      rintro ⟨j, rfl⟩
      exact n ⟨_, rfl, j.1, fun h => by simpa using List.find?_eq_none.1 e j h, rfl⟩
    · have := List.find?_some e
      rw [written, e, ← of_decide_eq_true this]
      exact patch_apart (i e' (.inr (List.mem_of_find?_eq_some e))) y b
  · exact patch_apart (clear_at pk i (fun m => n (by simpa [meets_right m] using m)) (.inl he)) y b
  · rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simpa only [List.not_mem_nil, Set.setOf_false, merge_empty] using end_hidden (fun f => middle L P ω pk f y b) _ _ sub
      (middle_loc L P ω pk y b) next (fun f r => ind (Guesses L f r.1 r.2)) _ (fun t r => guesses_rare L t r.1 r.2) Q ([], [], t₀)
      fun _ => Classical.arbitrary V
omit [Fintype X] [Fintype V] [Nonempty V] in
theorem blind_middle (f y b) (t : X × Y → V) : let v := fun e => patch (fun e => (e.2, y e)) f t (e.2, y e)
    let ε := ever (middle L P ω pk f y b) (Meets L others y) p ([], [], t₀)
    yes L (middle L P ω pk v y b) p ([], [], t₀) ≤ yes L (middle L P ω pk f y b) p ([], [], t₀) + ε ∧
    yes L (middle L P ω pk f y b) p ([], [], t₀) ≤ yes L (middle L P ω pk v y b) p ([], [], t₀) + ε := by
  refine until_bad (Inv := Clear others y) (fun c s i n => ⟨model_congr pk c s ?_ (fun _ _ => rfl) fun e he => ?_, clear_next pk c s i n⟩)
    _ (fun _ => ind_le_one _) _ (by simp [Clear])
  · rintro a rfl
    rw [written, written, find?_congr' fun e he => by rw [patch_apart (i e (.inr he))]]
  · exact patch_apart (clear_at pk i n (.inr he)) f t
variable [Fintype Y] [Nonempty Y]
omit [Fintype V] [Nonempty V] in
theorem ever_outputs (hn : Law.Calls (!·.isLeft) p n) (f b) :
    mean (unif (Fin U × X → Y)) (fun y => ever (middle L P ω pk f y b) (Meets L others y) p ([], [], t₀)) ≤ n * (U / Fintype.card Y) := by
  simpa only [List.not_mem_nil, or_self, Set.setOf_false, merge_empty] using ever_hidden (fun y => middle L P ω pk f y b)
    (fun s => {e | e ∈ s.1 ∨ e ∈ s.2.1}) (fun c s => {e | e ∈ asked L c s ∨ e ∈ shown L pk c s})
    (fun c s e => Or.imp (sub_asked c s ·) (sub_shown pk c s ·)) (fun t t' c s h => model_congr pk c s (fun a _ => by
      rw [written, written]
      rcases e : s.2.1.find? fun e => (e.2, f e) = a with _ | e'
      · rfl
      · exact h e' (.inr (sub_shown pk c s (List.mem_of_find?_eq_some e)))) (fun e he => h e (.inl he)) fun _ _ => rfl)
    (fun t c s r hr => by rw [(model_next pk c s r hr).1, (model_next pk c s r hr).2]) (Meets L others) (!·.isLeft) (U / Fintype.card Y)
    (fun t c s => meets_rare others_card others_congr _ t c s fun _ h => h) p n ([], [], t₀) (fun _ => Classical.arbitrary Y) hn
theorem near (hq : Counted Sum.isLeft onOut 1 q d h p) (hn : Law.Calls (!·.isLeft) p n) :
    let I := mean (unif (X × V → Y)) fun H => mean (unif (Fin U × X → V)) fun f =>
      yes L (model L P ω pk f (fun e => H (e.2, f e)) fun _ => H) p ([], [], t₀)
    let B := mean (unif (X × V → Y)) fun b => mean (unif (Fin U × X → Y)) fun y => mean (unif (X × Y → V)) fun t =>
      yes L (middle L P ω pk (fun e => t (e.2, y e)) y b) p ([], [], t₀)
    let δ : ℝ≥0∞ := .ofReal √(Core.work q d h * (U / Fintype.card V)) + n * (U / Fintype.card V) + n * (U / Fintype.card Y)
    I ≤ B + δ ∧ B ≤ I + δ := by
  intro I B δ
  let E (φ : (Fin U × X → Y) → (X × V → Y) → ℝ≥0∞) := mean (unif (Fin U × X → Y)) fun y => mean (unif (X × V → Y)) (φ y)
  have add {φ ψ ε} (h : ∀ y b, φ y b ≤ ψ y b + ε y b) : E φ ≤ E ψ + E ε := by
    simp only [E, ← mean_add]; exact mean_mono _ fun y _ => mean_mono _ fun b _ => h y b
  have eI : I = E fun y b => mean (unif (Fin U × X → V)) fun f => let H := patch (fun e => (e.2, f e)) y b
      yes L (model L P ω pk f (fun e => H (e.2, f e)) fun _ => H) p ([], [], t₀) := by
    refine (mean_comm ..).trans (Eq.trans ?_ ((mean_comm ..).trans (congrArg _ (funext fun y => mean_comm ..))))
    exact congrArg (mean (unif (Fin U × X → V))) (funext fun f => (mean_patch (fun e : Fin U × X => (e.2, f e)) _).symm)
  have eB : B = E fun y b => mean (unif (Fin U × X → V)) fun f => mean (unif (X × Y → V)) fun t =>
      yes L (middle L P ω pk (fun e => patch (fun e => (e.2, y e)) f t (e.2, y e)) y b) p ([], [], t₀) :=
    (mean_comm ..).trans (congrArg (mean (unif (Fin U × X → Y))) (funext fun y => congrArg (mean (unif (X × V → Y)))
      (funext fun b => (mean_patch (fun e : Fin U × X => (e.2, y e)) _).symm)))
  have e₂ : E (fun y b => mean (unif (Fin U × X → V)) fun f => ever (middle L P ω pk f y b) (Meets L others y) p ([], [], t₀)) ≤
      n * (U / Fintype.card Y) :=
    (mean_comm ..).le.trans (mean_le _ fun b _ => (mean_comm ..).le.trans (mean_le _ fun f _ => ever_outputs L P ω pk t₀ p hn f b))
  have e₁ (c) : E (fun _ _ => c) ≤ c := by simp [E]
  rw [eI, eB]
  constructor
  · refine (add fun y b => (ideal_middle L P ω pk t₀ p hq hn y b).1).trans ((add_le_add (add fun y b => ?_) (e₁ _)).trans
      ((add_le_add (add_le_add le_rfl e₂) le_rfl).trans (le_of_eq (by ring))))
    rw [← mean_add]; refine mean_mono _ fun f _ => ?_
    rw [← mean_add_const]; exact le_mean _ fun t _ => (blind_middle L P ω pk t₀ p f y b t).2
  · refine (add fun y b => (mean_mono _ fun f _ => mean_le _ fun t _ => (blind_middle L P ω pk t₀ p f y b t).1).trans (mean_add ..).le).trans
      ((add_le_add (add fun y b => (ideal_middle L P ω pk t₀ p hq hn y b).2) e₂).trans
      ((add_le_add (add_le_add le_rfl (e₁ _)) le_rfl).trans (le_of_eq (by ring))))
omit [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] in
/-- Public keys and values from one table. -/
theorem split_table (φ : (Fin U → V) → (Fin U × X → V) → ℝ≥0∞) :
    mean (unif (Fin U × Option X → V)) (fun f => φ (fun i => f (i, none)) fun e => f (e.1, some e.2)) =
      mean (unif (Fin U → V)) fun pk => mean (unif (Fin U × X → V)) (φ pk) := by
  rw [← mean_unif_pick (ι := Fin U) (ι' := Fin U × X) (s := fun e : Fin U × Option X => e.2.elim (.inl e.1) fun x => .inr (e.1, x))
    (by rintro ⟨i, _ | x⟩ ⟨j, _ | x'⟩ <;> simp)]
  rfl
theorem ideal_told (T : S.Told) (hT : T.Lifts) (A : L.Player Y U Prop) (hq : ∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk))
    (hn : Sends Sum.isLeft A n) {E₀} (hE : Tabled E₀ all) :
    |tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T A) - (S.upon E₀ Y).Pr (((L.told T Y U).game (unif Y)).run A ())| ≤
      √(Core.work q d h * (U / Fintype.card V)) + n * U / Fintype.card V + n * U / Fintype.card Y := by
  have δ : (.ofReal √(Core.work q d h * (U / Fintype.card V)) + n * (U / Fintype.card V) + n * (U / Fintype.card Y) : ℝ≥0∞) =
      .ofReal (√(Core.work q d h * (U / Fintype.card V)) + n * U / Fintype.card V + n * U / Fintype.card Y) := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [ENNReal.ofReal_div_of_pos, *, mul_div_assoc]
  have eI (g ω) : mean (unif (X × V → Y)) (fun H => mean (unif (Fin U × Option X → V)) fun f =>
      yes L (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, [])) = mean (unif (Fin U → V)) fun pk =>
      mean (unif (X × V → Y)) fun H => mean (unif (Fin U × X → V)) fun f =>
        yes L (model L (idealP g T ω) ω pk f (fun e => H (e.2, f e)) fun _ => H) (A pk) ([], [], T.start, []) := by
    rw [mean_comm (unif (Fin U → V))]; congr 1; funext H
    exact split_table fun pk f => yes L (model L (idealP g T ω) ω pk f (fun e => H (e.2, f e)) fun _ => H) (A pk) ([], [], T.start, [])
  have eB (φ : _ → _ → _ → _ → ℝ≥0∞) : (mean (unif (X × V → Y)) fun b => mean (unif (Fin U × X → Y)) fun y =>
      mean (unif (X × Y → V)) fun t => mean (unif (Fin U → V)) (φ b y t)) = mean (unif (Fin U → V)) fun pk =>
      mean (unif (X × V → Y)) fun b => mean (unif (Fin U × X → Y)) fun y => mean (unif (X × Y → V)) fun t => φ b y t pk :=
    (congrArg _ (funext fun b => (congrArg _ (funext fun y => mean_comm ..)).trans (mean_comm ..))).trans (mean_comm ..)
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨(rep_by _ _).le (rep_upon _) (fun g => ?_) hE, (rep_upon _).le (rep_by _ _) (fun g => ?_) hE⟩
  · refine (tellIdeal_eq g L T A hT).trans_le (le_trans ?_ (add_le_add (told_eq g L T A hT).ge le_rfl))
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
      mean_le_one _ fun _ => mean_ind_le_one ..) (by positivity) ?_
    simp only [eI, eB, ← δ, ← mean_add_const (unif (Fin U → V)), ← mean_add_const W.μ]
    exact mean_mono _ fun ω _ => mean_mono _ fun pk _ => (near L _ ω pk _ _ (hq pk) (hn pk)).1
  · refine (told_eq g L T A hT).trans_le (le_trans ?_ (add_le_add (tellIdeal_eq g L T A hT).ge le_rfl))
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (by positivity) ?_
    simp only [eI, eB, ← δ, ← mean_add_const (unif (Fin U → V)), ← mean_add_const W.μ]
    exact mean_mono _ fun ω _ => mean_mono _ fun pk _ => (near L _ ω pk _ _ (hq pk) (hn pk)).2
end Vrf.Ring.QHonest
