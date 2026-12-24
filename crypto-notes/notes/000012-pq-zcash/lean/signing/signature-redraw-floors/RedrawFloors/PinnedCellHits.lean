import RedrawFloors.LateRedrawForger
import RedrawFloors.PinnedHitStatement
/-! Pinned cells, and `MomentBound` on a set of cells. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y α : Type} [Fintype X] [Fintype Y]

lemma over_update (c : X → Option Y) {x : X} (hy : c x = none) (y : Y) (f' : X → Y) :
    over c (Function.update f' x y) = over (Function.update c x (some y)) f' := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [over, hy]
  · simp [over, Function.update_of_ne hz]

section Fixed
variable (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Finset X → Prop)

/-- The goal can be reached along the tree, each new cell being pinned (a fake value, the cell joins
B) or planted (a set of values of mass at least 1/G will do). -/
def Win : Q X Y α → (X → Option Y) → Finset X → Prop
  | .ret _, c, B => goal c B
  | .ask x k, c, B =>
      match c x with
      | some y => Win (k y) c B
      | none => (∃ y, Win (k y) (Function.update c x (some y)) (insert x B)) ∨
          1 ≤ G * (μ x).E fun y => ind (Win (k y) (Function.update c x (some y)) B)

/-- The pinned cells of the path that f takes. -/
def pin : Q X Y α → (X → Option Y) → Finset X → (X → Y) → Finset X
  | .ret _, _, B, _ => B
  | .ask x k, c, B, f =>
      match c x with
      | some y => pin (k y) c B f
      | none => pin (k (f x)) (Function.update c x (some (f x)))
          (if Win μ G goal (k (f x)) (Function.update c x (some (f x))) B then insert x B else B) f

lemma pin_sub (f : X → Y) : ∀ (t : Q X Y α) (c : X → Option Y) (B : Finset X),
    ∀ z ∈ pin μ G goal t c B f, z ∈ B ∨ c z = none
  | .ret _, _, _, _, h => Or.inl h
  | .ask x k, c, B, z, h => by
      unfold pin at h
      split at h
      · exact pin_sub f _ _ _ z h
      · rename_i hx
        by_cases hz : z = x
        · exact Or.inr (hz ▸ hx)
        · have := pin_sub f _ _ _ z h
          rw [Function.update_of_ne hz] at this
          split_ifs at this
          · simpa [hz] using this
          · exact this

lemma pin_lose (f : X → Y) : ∀ (t : Q X Y α) (c : X → Option Y) (B : Finset X),
    ¬ Win μ G goal t c B → (∀ x y, c x = some y → f x = y) →
    ∃ c', (∀ x y, c x = some y → c' x = some y) ∧ (∀ x ∈ t.calls f, c' x = some (f x)) ∧
      ¬ goal c' (pin μ G goal t c B f)
  | .ret _, c, _, h, _ => ⟨c, fun _ _ h => h, by simp [Q.calls], h⟩
  | .ask x k, c, B, h, hf => by
      unfold Win at h
      unfold pin
      split
      · rename_i y hy
        simp only [hy] at h
        obtain ⟨c', h1, h2, h3⟩ := pin_lose f _ c B h hf
        refine ⟨c', h1, fun z hz => ?_, h3⟩
        have e := hf x y hy
        simp only [Q.calls, e, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [e]; exact h1 _ _ hy
        · exact h2 z hz
      · rename_i hy
        simp only [hy, not_or, not_exists] at h
        obtain ⟨c', h1, h2, h3⟩ := pin_lose f (k (f x)) (Function.update c x (some (f x)))
          (if Win μ G goal (k (f x)) (Function.update c x (some (f x))) B then insert x B else B)
          (by split_ifs with hw
              · exact h.1 _
              · exact hw)
          (fun z y hz => by
            by_cases e : z = x
            · subst e; simpa using hz
            · rw [Function.update_of_ne e] at hz; exact hf z y hz)
        refine ⟨c', fun z y hz => h1 z y ?_, fun z hz => ?_, h3⟩
        · rw [Function.update_of_ne (fun e => by subst e; simp [hy] at hz)]; exact hz
        · simp only [Q.calls, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact h1 _ _ (by simp)
          · exact h2 z hz

lemma pin_moment {a : ℝ} (ha : 1 ≤ a) (hG : 0 < G) :
    ∀ (t : Q X Y α) (d : ℕ) (c : X → Option Y) (B : Finset X), t.Depth d → ¬ Win μ G goal t c B →
    (Law.pi μ).E (fun f' => a ^ (pin μ G goal t c B (over c f')).card)
      ≤ a ^ B.card * (1 + a / G) ^ d
  | .ret _, d, c, B, _, _ => by
      simp only [pin, Law.E_const]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  | .ask x k, d, c, B, hd, h => by
      have h1 : (1 : ℝ) ≤ 1 + a / G := le_add_of_nonneg_right (by positivity)
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hd.1; omega⟩
      have hd2 : ∀ y, (k y).Depth d := hd.2
      unfold Win at h
      cases hy : c x with
      | some y =>
        simp only [hy] at h
        simp only [pin, hy]
        exact (pin_moment ha hG _ d c B (hd2 y) h).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity))
      | none =>
        simp only [hy, not_or, not_exists, not_le] at h
        rw [pi_update μ x]
        have e2 : ∀ y f', over (Function.update c x (some y)) f' x = y := fun y f' => by simp [over]
        simp only [pin, hy, over_update c hy, e2]
        set K := a ^ B.card * (1 + a / G) ^ d with hK
        have K0 : 0 ≤ K := by positivity
        calc _ ≤ (μ x).E fun y =>
              K + K * a * ind (Win μ G goal (k y) (Function.update c x (some y)) B) := by
              refine Law.E_mono _ fun y => ?_
              split_ifs with hw
              · refine (pin_moment ha hG _ d _ _ (hd2 y) (h.1 y)).trans ?_
                have := pow_le_pow_right₀ ha (card_insert_le x B)
                have := mul_le_mul_of_nonneg_right this (show 0 ≤ (1 + a / G) ^ d by positivity)
                rw [ind_pos hw, hK]; rw [pow_succ] at this; rw [hK] at K0; linarith
              · refine (pin_moment ha hG _ d _ _ (hd2 y) hw).trans ?_
                rw [ind_neg hw]; linarith
          _ ≤ _ := by
              rw [Law.E_add, Law.E_const, Law.E_mul, pow_succ, ← mul_assoc, ← hK]
              have : ((μ x).E fun y => ind (Win μ G goal (k y) (Function.update c x (some y)) B))
                  ≤ 1 / G := by rw [le_div_iff₀ hG]; linarith [h.2]
              have := mul_le_mul_of_nonneg_left this (show 0 ≤ K * a by positivity)
              have e : K * (1 + a / G) = K + K * a * (1 / G) := by ring
              linarith
end Fixed

lemma Law.nonempty {Ω : Type} [Fintype Ω] (L : Law Ω) : Nonempty Ω := by
  by_contra h
  have := L.sum_one
  rw [not_nonempty_iff] at h
  simp at this

lemma piE_mono (μ : X → Law Y) {F H : (X → Y) → ℝ} (h : ∀ w, F w ≤ H w) : piE μ F ≤ piE μ H :=
  Law.E_mono _ h

lemma marg_sub (μ : X → Law Y) (V : Finset X) (F : (V → Y) → ℝ) :
    (Law.pi μ).E (fun w => F fun i => w i) = piE (fun i : V => μ i) F := by
  obtain ⟨w0⟩ := (Law.pi μ).nonempty
  have e1 : ∀ w : X → Y, (F fun i => w i)
      = ∑ u : V → Y, F u * ind (∀ k ∈ V, w k = if h : k ∈ V then u ⟨k, h⟩ else w0 k) := by
    intro w
    rw [sum_eq_single (fun i : V => w i)]
    · rw [ind_pos, mul_one]; intro k hk; simp [hk]
    · intro u _ hu
      rw [ind_neg, mul_zero]
      intro h; apply hu; ext i
      rw [h i i.2]; simp
    · simp
  simp only [e1, Law.E_sum, Law.E_mul, piE]
  unfold Law.E
  refine sum_congr (by ext; simp) fun u _ => ?_
  have := E_cyl μ V fun k => if h : k ∈ V then u ⟨k, h⟩ else w0 k
  unfold Law.E at this
  rw [this, mul_comm, cyl, ← prod_coe_sort]
  simp [Law.pi]

/-- `MomentBound` read on whole oracles: A = accepting with positive mass, I = the fixed cells. -/
structure Imp (μ : X → Law Y) (γ : ℝ) (V : Finset X) (acc A : (X → Y) → Prop)
    (I : (X → Y) → Finset X) : Prop where
  dep : ∀ f g, (∀ x ∈ V, g x = f x) → A g = A f ∧ I g = I f
  sub : ∀ g, I g ⊆ V
  ae : ∀ g, acc g → (Law.pi μ).p g ≠ 0 → A g
  mom : ∀ a : ℝ, 0 ≤ a → a ≤ (2 : ℝ) ^ (γ - 1) →
    (Law.pi μ).E (fun g => ind (A g) * a ^ (I g).card) ≤ 2
  hit : ∀ g, A g → ∀ m : ℕ, 1 ≤ m → 1 - V.card * (2 : ℝ) ^ γ / m ≤
    piE (fun p : V × Fin m => μ p.1) fun w => ind (∃ c : V → Fin m, ∀ f2 : X → Y,
      (∀ x ∈ I g, f2 x = g x) → (∀ i : V, (i : X) ∉ I g → f2 i = w (i, c i)) → acc f2)

lemma imp_exists (μ : X → Law Y) {γ : ℝ} (hγ : 0 < γ) (V : Finset X) (acc : (X → Y) → Prop)
    (hacc : ∀ f g, (∀ x ∈ V, g x = f x) → acc f → acc g) : ∃ A I, Imp μ γ V acc A I := by
  obtain ⟨B, I, hp, -, hb, hm⟩ := moment_bound V Y (fun i => μ i)
    (univ.filter fun y => 0 < ∏ i : V, (μ i).p (y i) ∧ ∃ g, acc g ∧ ∀ i : V, g i = y i) γ
    (fun y hy => (mem_filter.1 hy).2.1) hγ
  set Acc := univ.filter fun y : V → Y =>
    0 < ∏ i : V, (μ i).p (y i) ∧ ∃ g, acc g ∧ ∀ i : V, g i = y i with hAcc
  refine ⟨fun g => (fun i : V => g i) ∈ Acc,
    fun g => (I fun i : V => g i).map (Function.Embedding.subtype _), ?_, ?_, ?_, ?_, ?_⟩
  · intro f g h
    have : (fun i : V => g i) = fun i : V => f i := funext fun i => h i i.2
    simp only [this, and_self]
  · intro g x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact i.2
  · intro g h1 h2
    refine mem_filter.2 ⟨mem_univ _, prod_pos fun i _ => lt_of_le_of_ne ((μ i).nonneg _)
      (prod_ne_zero_iff.1 h2 i (mem_univ _)).symm, g, h1, fun _ => rfl⟩
  · intro a h0 h1
    simp only [card_map]
    rw [marg_sub μ V fun y => ind (y ∈ Acc) * a ^ (I y).card]
    exact hm a h0 h1
  · intro g hg m h1
    have := hb _ hg m h1
    rw [Fintype.card_coe] at this
    refine this.trans (piE_mono _ fun w => ind_mono fun ⟨c, hc⟩ => ⟨c, fun f2 a1 a2 => ?_⟩)
    obtain ⟨-, g', b1, b2⟩ := (mem_filter.1 (hp.sub _ hg hc)).2
    refine hacc g' f2 (fun x hx => ?_) b1
    rw [b2 ⟨x, hx⟩]
    unfold patch
    split_ifs with hi
    · exact a1 x (mem_map.2 ⟨_, hi, rfl⟩)
    · refine a2 ⟨x, hx⟩ fun h => hi ?_
      obtain ⟨i, h1, h2⟩ := mem_map.1 h
      have : i = ⟨x, hx⟩ := Subtype.ext h2
      exact this ▸ h1
end PlainSigFloors
