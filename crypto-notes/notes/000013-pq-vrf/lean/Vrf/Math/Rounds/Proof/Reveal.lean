import Vrf.Math.Rounds.Proof.Basic
import Common.Hops.Proof.Table
/-! # Revealing a list of points -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
open scoped ENNReal
variable {G Z D α β : Type} {RG : G → Type} {V : Z → Type} {T T' : Table V} {ν : (z : Z) → PMF (V z)} {l : List Z}

theorem mean_reveal (l : List Z) (T : Table V) (F : Table V → ℝ≥0∞) :
    mean (reveal ν l T) F = mean (lawWith (ro ν) (read l) T) fun r => F r.2 := mean_map _ _ _
theorem reveal_nil : reveal ν [] T = .pure T := PMF.pure_map _ _
theorem reveal_cons (z : Z) : reveal ν (z :: l) T = (ro ν z T).bind fun r => reveal ν l r.2 := PMF.map_bind _ _ _
theorem reveal_append (l l' : List Z) : reveal ν (l ++ l') T = (reveal ν l T).bind (reveal ν l') := by
  induction l generalizing T with
  | nil => rw [reveal_nil, PMF.pure_bind]; rfl
  | cons z l ih => simp only [List.cons_append, reveal_cons, PMF.bind_bind, ih]
theorem reveal_one {z : Z} (h : T z = none) : reveal ν [z] T = (ν z).map fun v => update T z (some v) := by
  rw [reveal_cons, ro_none ν h, PMF.bind_map]; simp only [reveal_nil]; rfl
/-- The table grows by the listed points. -/
theorem mem_reveal (h : T' ∈ (reveal ν l T).support) :
    Grows T T' ∧ (∀ z ∈ l, T' z ≠ none) ∧ ∀ z ∉ l, T' z = T z := by
  induction l generalizing T with
  | nil => rw [reveal_nil, PMF.support_pure] at h; cases h; exact ⟨.refl _, by simp, fun _ _ => rfl⟩
  | cons x l ih =>
    rw [reveal_cons] at h
    obtain ⟨r, hr, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨a, b, c⟩ := ih h
    refine ⟨(grows_ro hr).1.trans a, fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact a.ne_none (by simp [(grows_ro hr).2])
      · exact b z hz
    · rw [c z fun m => hz (by simp [m]), (mem_ro ν hr).1, update_of_ne fun e => hz (by simp [e])]
theorem reveal_known (h : ∀ z ∈ l, T z ≠ none) : reveal ν l T = .pure T := by
  induction l with
  | nil => exact reveal_nil
  | cons x l ih =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h x (by simp))
    rw [reveal_cons, ro_some ν hv, PMF.pure_bind]; exact ih fun z hz => h z (by simp [hz])
theorem calls_read (o : Z → Bool) (l : List Z) : Law.Calls o (read (V := V) l) (l.filter o).length := by
  induction l with
  | nil => trivial
  | cons x l ih => cases h : o x <;> simp [read, call, Law.Calls, bind, Prog.bind, h, ih]

/-! ## Calls that nobody reads change no result -/
theorem ro_comm (z x : Z) (T : Table V) (F : V x → Table V → ℝ≥0∞) :
    mean (ro ν z T) (fun a => mean (ro ν x a.2) fun b => F b.1 b.2) =
      mean (ro ν x T) fun b => mean (ro ν z b.2) fun a => F b.1 a.2 := by
  by_cases e : z = x
  · subst e
    refine mean_congr _ fun a ha => ?_
    rw [ro_some ν (grows_ro ha).2, mean_pure, mean_pure]
  have e' : x ≠ z := Ne.symm e
  rcases hz : T z with _ | v <;> rcases hx : T x with _ | w
  · rw [ro_none ν hz, ro_none ν hx, mean_map, mean_map]
    simp only [fun v => ro_none ν (T := update T z (some v)) ((update_of_ne e' ..).trans hx),
      fun v => ro_none ν (T := update T x (some v)) ((update_of_ne e ..).trans hz), mean_map]
    rw [mean_comm]; simp only [update_comm e]
  · rw [ro_none ν hz, ro_some ν hx, mean_map, mean_pure, ro_none ν hz, mean_map]
    simp only [fun v => ro_some ν (T := update T z (some v)) ((update_of_ne e' ..).trans hx), mean_pure]
  · rw [ro_some ν hz, ro_none ν hx, mean_map, mean_pure, ro_none ν hx, mean_map]
    simp only [fun v => ro_some ν (T := update T x (some v)) ((update_of_ne e ..).trans hz), mean_pure]
  · rw [ro_some ν hz, ro_some ν hx, mean_pure, mean_pure, ro_some ν hz, ro_some ν hx, mean_pure, mean_pure]
variable (E : Env G RG)
theorem mean_rom_inl (g : G) (e : E.σ) (T : Table V) (F : RG g × (rom E ν).σ → ℝ≥0∞) :
    mean ((rom E ν).answer (.inl g) (e, T)) F = mean (E.answer g e) fun r => F (r.1, r.2, T) := mean_map _ _ _
theorem mean_rom_inr (z : Z) (e : E.σ) (T : Table V) (F : V z × (rom E ν).σ → ℝ≥0∞) :
    mean ((rom E ν).answer (.inr z) (e, T)) F = mean (ro ν z T) fun r => F (r.1, e, r.2) := mean_map _ _ _
theorem idle_call (p : World RG V α) (φ : α → ℝ≥0∞) (z : Z) (e : E.σ) (T : Table V) :
    mean (ro ν z T) (fun a => mean (lawWith (rom E ν).answer p (e, a.2)) fun r => φ r.1) =
      mean (lawWith (rom E ν).answer p (e, T)) fun r => φ r.1 := by
  induction p generalizing e T with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask c k ih =>
    rcases c with g | x
    · simp only [lawWith, rom, mean_bind, mean_map]
      rw [mean_comm]; exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · simp only [lawWith, mean_bind]
      refine Eq.trans ?_ ((ro_comm (ν := ν) z x T fun v T' => mean (lawWith (rom E ν).answer (k v) (e, T')) fun r => φ r.1).trans ?_)
      · exact congrArg _ (funext fun a => mean_map _ _ _)
      · exact (congrArg _ (funext fun b : V x × Table V => ih b.1 e b.2)).trans (mean_rom_inr E x e T fun a => mean (lawWith _ (k a.1) a.2) fun r => φ r.1).symm
theorem idle_reveal (p : World RG V α) (φ : α → ℝ≥0∞) (l : List Z) (e : E.σ) (T : Table V) :
    mean (reveal ν l T) (fun T' => mean (lawWith (rom E ν).answer p (e, T')) fun r => φ r.1) =
      mean (lawWith (rom E ν).answer p (e, T)) fun r => φ r.1 := by
  induction l generalizing T with
  | nil => rw [reveal_nil, mean_pure]
  | cons z l ih => rw [reveal_cons, mean_bind]; simp only [ih]; exact idle_call E p φ z e T

/-! ## Fresh cells -/
section Fill
variable {I : Type} {e : I → Z}
def fill (e : I → Z) (g : (i : I) → V (e i)) : List I → Table V → Table V
  | [], T => T
  | i :: l, T => fill e g l (update T (e i) (some ((T (e i)).getD (g i))))
theorem fill_known {g : (i : I) → V (e i)} {l : List I} {z : Z} {v : V z} (h : T z = some v) : fill e g l T z = some v := by
  induction l generalizing T with
  | nil => exact h
  | cons i l ih =>
    refine ih ?_
    by_cases c : z = e i
    · subst c; simp [h]
    · rwa [update_of_ne c]
theorem fill_new (he : Injective e) {g : (i : I) → V (e i)} {l : List I} {i : I} (m : i ∈ l) (h : T (e i) = none) :
    fill e g l T (e i) = some (g i) := by
  induction l generalizing T with
  | nil => simp at m
  | cons j l ih =>
    by_cases c : i = j
    · subst c; exact fill_known (l := l) (by rw [update_self, h]; rfl)
    · exact ih (by simpa [c] using m) (by rwa [update_of_ne (he.ne c)])
theorem fill_update {g : (i : I) → V (e i)} {l : List I} {i : I} (v : V (e i)) (h : T (e i) ≠ none) :
    fill e (update g i v) l T = fill e g l T := by
  induction l generalizing T with
  | nil => rfl
  | cons j l ih =>
    have : (T (e j)).getD (update g i v j) = (T (e j)).getD (g j) := by
      by_cases c : j = i
      · subst c; obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h; simp [hw]
      · rw [update_of_ne c]
    rw [fill, fill, this]; refine ih ?_
    by_cases c : e i = e j
    · rw [c]; simp
    · rwa [update_of_ne c]
theorem reveal_fill [Fintype I] [∀ i, Fintype (V (e i))] [∀ i, Nonempty (V (e i))] (hν : ∀ i, ν (e i) = unif _) (l : List I)
    (T : Table V) : reveal ν (l.map e) T = (unif ((i : I) → V (e i))).map fun g => fill e g l T := by
  induction l generalizing T with
  | nil => exact reveal_nil.trans (PMF.map_const _ _).symm
  | cons i l ih =>
    rw [List.map_cons, reveal_cons]
    rcases h : T (e i) with _ | v
    · rw [ro_none ν h, PMF.bind_map, hν i]
      refine Eq.trans ?_ (Hop.Moment.unif_redraw i fun g => PMF.pure (fill e g (i :: l) T))
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun v => (ih _).trans (congrArg _ (funext fun g => congrArg PMF.pure ?_)))
      simp only [fill, h, Option.getD_none, update_self]
      exact (fill_update v (by simp)).symm
    · rw [ro_some ν h, PMF.pure_bind, ih]
      simp only [fill, h, Option.getD_some]; rw [← h, update_eq_self]
end Fill
theorem fresh : Fresh := by
  intro Z I V _ ν e l T _ _ he hν hl h0
  refine ⟨?_, fun T' h => (mem_reveal h).2.2⟩
  obtain ⟨l', rfl⟩ : ∃ l' : List I, l = l'.map e := by
    clear h0; replace hl := fun z => (hl z).1
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons z l ih =>
      obtain ⟨l', rfl⟩ := ih fun x hx => hl x (by simp [hx])
      obtain ⟨i, rfl⟩ := hl z (by simp)
      exact ⟨i :: l', rfl⟩
  rw [reveal_fill hν, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun g => funext fun i => fill_new he ?_ (h0 i))
  obtain ⟨j, hj, c⟩ := List.mem_map.1 ((hl (e i)).2 ⟨i, rfl⟩)
  exact he c ▸ hj

theorem grinding : Grinding := by
  intro A C μ κ ok bad
  simp only [chance_eq, mean_bind, mean_map, ind_and, mean_mul, mean_mul_const, ENNReal.toReal_mul]
end Vrf.Rounds
