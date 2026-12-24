import FeedForward
open Finset QueryDatabase Polynomial FeedForward
namespace GrayBox
variable {Y X : Type*} [DecidableEq Y] [Fintype X] {H A B F : Type*}

theorem lg_rep {l : List (Y × X)} {y x} (h : lg l y = some x) : lg ((y, x) :: l) = lg l := by
  simp only [lg]; rw [← h, Function.update_eq_self]

/-- A nonzero polynomial of degree ≤ d vanishes on a fraction ≤ d/|E|. -/
theorem dens_poly {E : Type*} [Field E] [Fintype E] (p : E[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    Dens (fun x => p.eval x = 0) (d / Fintype.card E) := by
  classical
  unfold Dens
  rw [div_mul_cancel₀ _ (by simp)]
  refine Nat.cast_le.mpr (le_trans (card_le_degree_of_subset_roots fun x hx => ?_) hd)
  rw [mem_roots hp]; simpa using hx

/-- A map that can be shifted by any amount is uniform. -/
theorem dens_shift {V : Type*} [AddCommGroup X] [AddCommGroup V] [Fintype V] (f : X → V) (σ : V → X)
    (h : ∀ x v, f (x + σ v) = f x + v) (c : V) : Dens (fun x => f x = c) (1 / Fintype.card V) := by
  classical
  unfold Dens
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by simp [Fintype.card_pos]), ← Nat.cast_mul, Nat.cast_le,
    ← card_univ, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 + σ p.2) (fun _ _ => by simp) ?_
  rintro ⟨s, v⟩ h1 ⟨s', v'⟩ h2 hh
  have a : f s = c := by simpa using h1
  have b : f s' = c := by simpa using h2
  have e := congrArg f hh
  simp only [h, a, b, add_right_inj] at e
  subst e
  simpa using hh

/-- A challenge with grinding bits: valid with density ρ, and uniform on the valid answers. -/
def Reg {Ω : Type*} [Fintype Ω] (ok : X → Prop) (coin : X → Ω) (ρ : ℝ) : Prop :=
  ∀ w, Dens (fun x => ok x ∧ coin x = w) (ρ / Fintype.card Ω)

theorem Reg.push {Ω : Type*} [Fintype Ω] [Nonempty Ω] {ok : X → Prop} {coin : X → Ω} {ρ e : ℝ} (h : Reg ok coin ρ)
    (hρ : 0 ≤ ρ) {R : Ω → Prop} (hR : Dens R e) : Dens (fun x => ok x ∧ R (coin x)) (ρ * e) := by
  classical
  have hc : (0 : ℝ) < Fintype.card Ω := by simp [Fintype.card_pos]
  refine (Dens.union (univ.filter R) _ fun w _ => h w).mono (fun x hx => ⟨coin x, by simp [hx.2], hx.1, rfl⟩) ?_
  have : ((univ.filter R).card : ℝ) ≤ e * Fintype.card Ω := by unfold Dens at hR; convert hR
  calc _ ≤ e * Fintype.card Ω * (ρ / Fintype.card Ω) := by gcongr
    _ = _ := by field_simp

/-- An instance: the answer consists of a challenge, grinding bits and a rest, and is valid if the bits are a fixed string. -/
theorem reg_equiv {Ω Wb T : Type*} [Fintype Ω] [Fintype Wb] [Fintype T] (e : X ≃ Ω × Wb × T) (w0 : Wb) :
    Reg (fun x => (e x).2.1 = w0) (fun x => (e x).1) (1 / Fintype.card Wb) := by
  classical
  intro w
  have : Nonempty Ω := ⟨w⟩
  have : Nonempty Wb := ⟨w0⟩
  unfold Dens
  have : (1 : ℝ) / Fintype.card Wb / Fintype.card Ω * Fintype.card X = (Fintype.card T : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]; push_cast; field_simp
  rw [this, Nat.cast_le, ← card_univ]
  refine card_le_card_of_injOn (fun x => (e x).2.2) (fun _ _ => by simp) fun a ha b hb h => e.injective ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  exact Prod.ext (ha.2.trans hb.2.symm) (Prod.ext (ha.1.trans hb.1.symm) h)

/-- The same with a set of valid strings, of density ρ. -/
theorem reg_set {Ω Wb T : Type*} [Fintype Ω] [Fintype Wb] [Nonempty Wb] [Fintype T] (e : X ≃ Ω × Wb × T)
    (S : Wb → Prop) (ρ : ℝ) (hS : Dens S ρ) : Reg (fun x => S (e x).2.1) (fun x => (e x).1) ρ := by
  classical
  intro w
  have : Nonempty Ω := ⟨w⟩
  refine (Dens.union (univ.filter S) _ fun w0 _ => reg_equiv e w0 w).mono
    (fun x hx => ⟨_, by simp [hx.1], rfl, hx.2⟩) ?_
  have a : ((univ.filter S).card : ℝ) ≤ ρ * Fintype.card Wb := by unfold Dens at hS; convert hS
  have b : (0 : ℝ) < Fintype.card Wb := by simp [Fintype.card_pos]
  calc _ ≤ ρ * Fintype.card Wb * (1 / Fintype.card Wb / Fintype.card Ω) := by gcongr
    _ = _ := by field_simp

variable [Fintype Y]
/-- Events with one challenge: data C that is fixed before the point q h is asked, then a bad answer of density e. -/
theorem one_rom (q : H → Y) (hq : q.Injective) (C : List (Y × X) → H → B) (hC : Stable q C)
    (Bad : H → B → X → Prop) (e : ℝ) (he : 0 ≤ e) (hb : ∀ l h, Dens (Bad h (C l h)) e)
    (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q) :
    PrLe t (fun l => ∃ h x, lg l (q h) = some x ∧ Bad h (C l h) x) (Q * e) := by
  have := tr_lemma (fun l => ∃ h x, lg l (q h) = some x ∧ Bad h (C l h) x) (fun _ => e) (fun _ => he) Q
    (by simp [lg]) ?_ ?_ t hQ
  · simpa using this
  · intro l y hP _
    have key : ∀ x0, (∃ h x, lg ((y, x0) :: l) (q h) = some x ∧ Bad h (C ((y, x0) :: l) h) x) →
        ∃ h, q h = y ∧ Bad h (C l h) x0 := by
      rintro x0 ⟨h, x, r, m⟩
      rw [hC _ _ _ (by simp [r])] at m
      by_cases e : q h = y
      · subst e; simp [lg] at r; exact ⟨h, rfl, r ▸ m⟩
      · simp only [lg, Function.update_of_ne e] at r; exact absurd ⟨h, x, r, m⟩ hP
    by_cases e : ∃ h, q h = y
    · obtain ⟨h, rfl⟩ := e
      refine (hb l h).mono (fun x hx => ?_) le_rfl
      obtain ⟨h', e, r⟩ := key x hx
      obtain rfl := hq e
      exact r
    · exact Dens.none (fun x hx => e ((key x hx).imp fun _ h => h.1)) he
  · rintro l y x0 hP hy ⟨h, x, r, m⟩
    rw [hC _ _ _ (by simp [r])] at m
    rw [lg_rep hy] at r
    exact hP ⟨h, x, r, m⟩

omit [DecidableEq Y] [Fintype Y] in
/-- The union bound with a density for each event. -/
theorem dens_sum {Z : Type*} (S : Finset Z) (R : Z → X → Prop) (e : Z → ℝ) (h : ∀ z, Dens (R z) (e z)) :
    Dens (fun x => ∃ z ∈ S, R z x) (∑ z ∈ S, e z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Dens.none (by simp) (by simp)
  | insert a S ha ih => exact ((h a).or ih).mono (by simp) (by rw [sum_insert ha])

/-- Two different challenges, each valid under its own test, give the same point. -/
def Pair (q : H → Y) (C : List (Y × X) → H → Finset A) (ok : List (Y × X) → H → X → Prop) (pt : A → X → F)
    (l : List (Y × X)) : Prop :=
  ∃ h h' x x' a a', h ≠ h' ∧ Rec q C l h x a ∧ Rec q C l h' x' a' ∧ ok l h x ∧ ok l h' x' ∧ pt a x = pt a' x'

/-- A collision across two challenges. The test ok l h and the list C l h are fixed before the point q h is asked.
The answer is valid with density ρ l h, and g bounds ρ l h times the length of the list, so that a query yields at
most g items on average. A valid answer takes one item to a given point with density ρ l h times e. -/
theorem pair_rom (q : H → Y) (hq : q.Injective) (C : List (Y × X) → H → Finset A) (hC : Stable q C)
    (ok : List (Y × X) → H → X → Prop) (hO : Stable q ok) (pt : A → X → F) (ρ : List (Y × X) → H → ℝ) (g e : ℝ)
    (hρ : ∀ l h, 0 ≤ ρ l h) (g0 : 0 ≤ g) (he : 0 ≤ e) (hg : ∀ l h, ρ l h * (C l h).card ≤ g)
    (hok : ∀ l h, Dens (ok l h) (ρ l h)) (hp : ∀ l h a c, Dens (fun x => ok l h x ∧ pt a x = c) (ρ l h * e))
    (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q) :
    PrLe t (Pair q C ok pt) (Q ^ 2 / 2 * (g * g * e)) := by
  classical
  letI : Fintype H := Fintype.ofInjective q hq
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = g * e := ⟨_, rfl⟩
  have k0 : 0 ≤ κ := by rw [hκ]; positivity
  -- the number of items of the challenge h if it has a valid answer, and the sum over all challenges
  obtain ⟨wt, hw⟩ : ∃ wt : List (Y × X) → H → ℝ, ∀ l h,
      wt l h = if ∃ x, lg l (q h) = some x ∧ ok l h x then ((C l h).card : ℝ) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N, hs⟩ : ∃ N : List (Y × X) → ℝ, ∀ l, N l = ∑ h, wt l h := ⟨_, fun _ => rfl⟩
  have w0 : ∀ l h, 0 ≤ wt l h := fun l h => by rw [hw]; split_ifs <;> positivity
  have N0 : ∀ l, 0 ≤ N l := fun l => by rw [hs]; exact sum_nonneg fun h _ => w0 l h
  have same : ∀ p l h, lg (p :: l) (q h) = lg l (q h) → wt (p :: l) h = wt l h := fun p l h e => by
    cases u : lg l (q h) with
    | none => simp [hw, e, u]
    | some x =>
      have s : (lg (p :: l) (q h)).isSome := by simp [e, u]
      simp only [hw, e, hC p l h s, hO p l h s]
  have old : ∀ {p l h x a}, Rec q C (p :: l) h x a → ok (p :: l) h x → ok l h x := fun {p l h x a} r o => by
    rwa [hO p l h (by simp [r.1])] at o
  have := sm_lemma (fun l => (if Pair q C ok pt l then 1 else 0) + κ * N l * (Q - l.length : ℕ)
      + κ * g * (Q - l.length : ℕ) ^ 2 / 2) Q (Pair q C ok pt)
    (fun l => by have := N0 l; positivity) (fun l h => ?_) (fun l y hl hy => ?_) (fun l y x hl hy => ?_) t hQ
  · have z : ¬ Pair q C ok pt [] := by simp [Pair, Rec, lg]
    have n : N [] = 0 := by simp [hs, hw, lg]
    unfold PrLe
    refine le_trans (by convert this) (le_of_eq ?_)
    simp only [z, n, ite_false, List.length_nil, Nat.sub_zero, hκ]; ring
  · have := N0 l
    simp only [h, ite_true]; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, r = Q - (l.length + 1) := ⟨_, rfl⟩
    have r1 : Q - l.length = r + 1 := by omega
    simp only [List.length_cons, r1, ← hr]
    have other : ∀ x h, q h ≠ y → wt ((y, x) :: l) h = wt l h := fun x h e =>
      same _ _ _ (by simp only [lg, Function.update_of_ne e])
    -- a valid answer adds c items, and it is valid with a density σ such that σ c ≤ g
    obtain ⟨v, c, σ, c0, hv, hσ, hN⟩ : ∃ (v : X → Prop) (c σ : ℝ), 0 ≤ c ∧ Dens v σ ∧ σ * c ≤ g ∧
        ∀ x, N ((y, x) :: l) ≤ N l + if v x then c else 0 := by
      by_cases e : ∃ h, q h = y
      · obtain ⟨h, rfl⟩ := e
        refine ⟨ok l h, (C l h).card, ρ l h, Nat.cast_nonneg _, hok l h, hg l h, fun x => ?_⟩
        have s : (lg ((q h, x) :: l) (q h)).isSome := by simp [lg]
        have a : wt ((q h, x) :: l) h = if ok l h x then ((C l h).card : ℝ) else 0 := by
          simp only [hw, hC _ l h s, hO _ l h s]; simp [lg]
        have b : ∑ h' ∈ univ.erase h, wt ((q h, x) :: l) h' = ∑ h' ∈ univ.erase h, wt l h' :=
          sum_congr rfl fun h' m => other x h' fun e => ne_of_mem_erase m (hq e)
        rw [hs, hs, ← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ (wt l) (mem_univ h), a, b]
        have := w0 l h
        linarith
      · refine ⟨fun _ => False, 0, 0, le_rfl, Dens.none (by simp) le_rfl, by simpa using g0, fun x => ?_⟩
        simp only [hs, ite_self, add_zero]
        exact (sum_congr rfl fun h _ => other x h fun a => e ⟨h, a⟩).le
    have hD : Dens (fun x => ¬ Pair q C ok pt l ∧ Pair q C ok pt ((y, x) :: l)) (N l * κ) := by
      refine (dens_sum univ (fun h' x0 => ∃ h x', q h = y ∧ lg l (q h') = some x' ∧ ok l h' x' ∧
        ∃ a' ∈ C l h', ∃ a ∈ C l h, ok l h x0 ∧ pt a x0 = pt a' x') (fun h' => wt l h' * κ) fun h' => ?_).mono ?_
        (by rw [← sum_mul, hs])
      · by_cases e : ∃ h x', q h = y ∧ lg l (q h') = some x' ∧ ok l h' x'
        · obtain ⟨h, x', rfl, e, o⟩ := e
          refine (Dens.prod (C l h') (C l h) _ (mul_nonneg (hρ l h) he) le_rfl le_rfl
            fun a' a => hp l h a (pt a' x')).mono ?_ ?_
          · rintro x0 ⟨h1, x2, e1, e3, -, r⟩
            obtain rfl := hq e1
            obtain rfl := Option.some.inj (e.symm.trans e3)
            exact r
          · have a : wt l h' = (C l h').card := by rw [hw, if_pos ⟨x', e, o⟩]
            have b := mul_le_mul_of_nonneg_right (hg l h) he
            rw [a, hκ, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        · exact Dens.none (fun x ⟨h, x', a, b, c, _⟩ => e ⟨h, x', a, b, c⟩) (mul_nonneg (w0 l h') k0)
      · rintro x0 ⟨hP, h, h', x, x', a, a', n, r, r', o, o', m⟩
        replace o := old r o; replace o' := old r' o'
        replace r := r.step hC; replace r' := r'.step hC
        rcases r with r | ⟨e, rfl, r⟩ <;> rcases r' with r' | ⟨e', rfl, r'⟩
        · exact absurd ⟨h, h', x, x', a, a', n, r.1, r'.1, o, o', m⟩ hP
        · exact ⟨h, mem_univ _, h', x, e', r.1.1, o, a, r.1.2, a', r', o', m.symm⟩
        · exact ⟨h', mem_univ _, h, x', e, r'.1.1, o', a', r'.1.2, a, r, o, m⟩
        · exact absurd (hq (e.trans e'.symm)) n
    have s1 := sum_ite_le (a := 1) (b := (if Pair q C ok pt l then 1 else 0)) hD zero_le_one
    have s2 := sum_ite_le (a := κ * r * c) (b := κ * N l * r + κ * g * r ^ 2 / 2) hv (by positivity)
    refine le_trans (le_trans (sum_le_sum fun x _ => ?_) (sum_add_distrib.le.trans (add_le_add s1 s2))) ?_
    · have := mul_le_mul_of_nonneg_left (hN x) (show 0 ≤ κ * r by positivity)
      by_cases a : Pair q C ok pt l <;> by_cases b : Pair q C ok pt ((y, x) :: l) <;> by_cases c : v x <;>
        simp only [a, b, c, ite_true, ite_false, not_true, not_false_iff, and_true, and_false, false_and] at this ⊢ <;>
        linarith
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := mul_nonneg k0 g0
      have := mul_le_mul_of_nonneg_left hσ (show 0 ≤ κ * r by positivity)
      push_cast; nlinarith
  · have a : Pair q C ok pt ((y, x) :: l) → Pair q C ok pt l := by
      rintro ⟨h, h', x, x', a, a', n, r, r', o, o', m⟩
      exact ⟨h, h', x, x', a, a', n, r.rep hC hy, r'.rep hC hy, old r o, old r' o', m⟩
    have b : N ((y, x) :: l) = N l := by
      rw [hs, hs]; exact sum_congr rfl fun h _ => same _ _ _ (by rw [lg_rep hy])
    have c : Q - ((y, x) :: l).length ≤ Q - l.length := by simp only [List.length_cons]; omega
    have d : (if Pair q C ok pt ((y, x) :: l) then (1 : ℝ) else 0) ≤ if Pair q C ok pt l then 1 else 0 := by
      split_ifs with u v <;> first | exact absurd (a u) v | norm_num
    have := N0 l
    simp only [b]; gcongr
end GrayBox
#print axioms GrayBox.one_rom
#print axioms GrayBox.pair_rom
#print axioms GrayBox.Reg.push
#print axioms GrayBox.reg_equiv
#print axioms GrayBox.reg_set
