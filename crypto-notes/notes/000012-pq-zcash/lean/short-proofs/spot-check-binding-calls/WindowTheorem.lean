import Mathlib
import PinningCascade
import WindowClaim

open Finset Classical

/-! ### Window theorem: half-steps, the window condition, adaptive queries, union over late pins -/
namespace SpotCheckBinding.CascadeBinding
variable {M : ℕ} {n σ : ℕ → ℕ} {X : Type} (C : ℕ) (E : ∀ s, Fin (n s) → Z M n σ s → X)

/-- a half-step: the DB grows, answers appear only at points asked before, under one label. -/
structure Half (d d' : DB n σ X) : Prop where
  le : d.le d'
  asked : ∀ s i x y, d'.ans s i x = some y → d.asked s i x
  one : ∃ p : Option (Σ s, Fin (n s)), ∀ s i x, d'.ans s i x ≠ d.ans s i x → p = some ⟨s, i⟩

/-- c' = c except that one coordinate may be c - 1. -/
def OneOff (c' c : ℕ → ℕ) : Prop := ∃ s0, ∀ s, c' s = c s ∨ (s = s0 ∧ c' s + 1 = c s)

/-- One half-step moves at most one cor, by at most 1. -/
theorem cor_step {d d' : DB n σ X} (h : Half d d') (z : ∀ s, Z M n σ s) :
    OneOff (fun s => cor E d s (z (s+1))) (fun s => cor E d' s (z (s+1))) := by
  obtain ⟨p, hp⟩ := h.one
  refine ⟨(p.map (·.1)).getD 0, fun s => ?_⟩
  by_cases hs : ∃ i, p = some ⟨s, i⟩
  · obtain ⟨i, rfl⟩ := hs
    have a : cor E d s (z (s+1)) ≤ cor E d' s (z (s+1)) :=
      card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h.le.2.1 _ _ _ _ (mem_filter.mp hi).2⟩
    have b : cor E d' s (z (s+1)) ≤ cor E d s (z (s+1)) + 1 := by
      refine le_trans (card_le_card ?_) (card_insert_le i _)
      intro j hj
      rw [mem_insert, mem_filter]
      by_cases e : d'.ans s j (E s j (z (s+1)).1) = d.ans s j (E s j (z (s+1)).1)
      · exact Or.inr ⟨mem_univ _, e ▸ (mem_filter.mp hj).2⟩
      · left
        have := hp _ _ _ e
        simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        exact this.symm
    simp only [Option.map_some, Option.getD_some, true_and]
    omega
  · left
    simp only [cor]
    congr 1
    refine filter_congr fun i _ => ?_
    have : d'.ans s i (E s i (z (s+1)).1) = d.ans s i (E s i (z (s+1)).1) := by
      by_contra e; exact hs ⟨i, hp _ _ _ e⟩
    rw [this]

variable (M n σ) in
/-- **The window condition** in product form; stratum s+1, counting from 1,
has index s, so s+1 ≥ max(T,1) reads T ≤ s+1. -/
def WindowCondition (J : ℕ) (δ τ : ℝ) : Prop :=
  ∀ T ≤ J, ∃ θ : ℝ, 0 < θ ∧ ∀ c c' : ℕ → ℕ, (∀ s, c s ≤ n s) → OneOff c' c →
    (C:ℤ) - 74 < window M C c (fun s => supF (σ s) (n s) (c' s) + oF (n s)) T J →
    ∏ s ∈ univ.filter (fun s : Fin J => T ≤ s.val + 1), CascadePassMoment.binE (n s - c s) (2^σ s)
      (fun k => (((c s : ℝ) + k) / n s) ^ θ) ≤ δ * τ ^ θ

/-- halfstep composed with claim: if φ_J > C-74 before a half-step d → d', then with the
answers of d' kept and all other calls of z fresh, Pr[pp(z) > τ] ≤ δ. -/
theorem half_claim {J : ℕ} {δ τ : ℝ} (hτ : 0 < τ) (hD : WindowCondition M n σ C J δ τ)
    {d d' : DB n σ X} (h : Half d d') (z : ∀ s, Z M n σ s) (hz : ∀ s, (z (s+1)).1 = z s)
    (hu : ¬ Phi C E d J (z J) + 74 ≤ C) :
    ((univ.filter fun ω => τ < CascadePassMoment.pp (fun s : Fin J => n s) (fun s => σ s)
      (fun s i => d'.ans s i (E s i (z (s+1)).1)) (fun s => (z (s+1)).2) ω).card : ℝ)
      ≤ δ * Fintype.card (∀ s : Fin J, Fin (n s) → Fin (2^σ s)) := by
  obtain ⟨T, hT, hw⟩ := halfstep C E d d' h.asked z hz J hu
  obtain ⟨θ, hθ, H⟩ := hD T hT
  have := H _ _ (fun s => (card_le_univ _).trans (Fintype.card_fin _).le) (cor_step E h z) hw
  have := CascadePassMoment.claim (fun s : Fin J => n s) (fun s => σ s)
      (fun s i => d'.ans s i (E s i (z (s+1)).1)) (fun s => (z (s+1)).2) _ θ δ τ hθ hτ this
  convert this

variable (n σ X) in
/-- the (cut) oracle on the labels (s,i), s < J. -/
abbrev Orc (J : ℕ) := ∀ s : Fin J, Fin (n s) → X → Fin (2^σ s)

variable (n X) in
inductive Move
  | ask (p : Σ s, Fin (n s)) (x : X)
  | answer (p : Σ s, Fin (n s)) (x : X)
  | star (x : X)

variable {J : ℕ}
noncomputable def step (G : Orc n σ X J) (d : DB n σ X) : Move n X → DB n σ X
  | .ask p x0 => ⟨fun s i x => d.asked s i x ∨ (p = ⟨s, i⟩ ∧ x = x0), d.ans, d.star,
      fun s i x y h => Or.inl (d.ans_asked s i x y h)⟩
  | .answer p x0 => ⟨d.asked, fun s i x =>
        if h : s < J ∧ p = ⟨s, i⟩ ∧ x = x0 ∧ d.asked s i x then some (G ⟨s, h.1⟩ i x) else d.ans s i x,
      d.star, fun s i x y h => by
        split_ifs at h with h'
        · exact h'.2.2.2
        · exact d.ans_asked s i x y h⟩
  | .star x0 => ⟨d.asked, d.ans, fun x => d.star x ∨ x = x0, d.ans_asked⟩

/-- an adaptive, unbounded, deterministic adversary: the next half-step is any function of the time
and the DB. -/
noncomputable def run (A : ℕ → DB n σ X → Move n X) (G : Orc n σ X J) : ℕ → DB n σ X
  | 0 => ⟨fun _ _ _ => False, fun _ _ _ => none, fun _ => False, by simp⟩
  | t+1 => step G (run A G t) (A t (run A G t))

variable (A : ℕ → DB n σ X → Move n X)
lemma run_cons (G : Orc n σ X J) : ∀ t (s : Fin J) i x y,
    (run A G t).ans s i x = some y → y = G s i x
  | 0, _, _, _, _, h => by simp [run] at h
  | t+1, s, i, x, y, h => by
    simp only [run] at h
    cases hm : A t (run A G t) <;> rw [hm] at h <;> simp only [step] at h
    · exact run_cons G t s i x y h
    · split_ifs at h
      · exact (Option.some.inj h).symm
      · exact run_cons G t s i x y h
    · exact run_cons G t s i x y h

theorem run_half (G : Orc n σ X J) (t : ℕ) : Half (run A G t) (run A G (t+1)) := by
  simp only [run]
  cases A t (run A G t) with
  | ask p x => exact ⟨⟨fun _ _ _ h => Or.inl h, fun _ _ _ _ h => h, fun _ h => h⟩,
      (run A G t).ans_asked, none, fun _ _ _ h => absurd rfl h⟩
  | star x => exact ⟨⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => Or.inl h⟩,
      (run A G t).ans_asked, none, fun _ _ _ h => absurd rfl h⟩
  | answer p x0 =>
    refine ⟨⟨fun _ _ _ h => h, fun s i x y h => ?_, fun _ h => h⟩,
      (step G (run A G t) (.answer p x0)).ans_asked, some p, fun s i x h => ?_⟩
    · simp only [step]
      split_ifs with h'
      · rw [run_cons A G t ⟨s, h'.1⟩ i x y h]
      · exact h
    · simp only [step] at h
      split_ifs at h with h'
      · rw [h'.2.1]
      · exact absurd rfl h

lemma run_le (G : Orc n σ X J) {t t' : ℕ} (h : t ≤ t') : (run A G t).le (run A G t') := by
  induction h with
  | refl => exact ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
  | @step m _ ih =>
    have := (run_half A G m).le
    exact ⟨fun _ _ _ h => this.1 _ _ _ (ih.1 _ _ _ h), fun _ _ _ _ h => this.2.1 _ _ _ _ (ih.2.1 _ _ _ _ h),
      fun _ h => this.2.2 _ (ih.2.2 _ h)⟩

/-- the run up to time t depends only on the answers given up to time t. -/
lemma adapted (G G' : Orc n σ X J) (t : ℕ)
    (h : ∀ (s : Fin J) i x, (run A G t).ans s i x ≠ none → G' s i x = G s i x) :
    ∀ t' ≤ t, run A G' t' = run A G t'
  | 0, _ => rfl
  | t'+1, ht => by
    have ih := adapted G G' t h t' (by omega)
    have hle := (run_le A G ht).2.1
    simp only [run, ih] at hle ⊢
    cases hm : A t' (run A G t') with
    | ask p x => rfl
    | star x => rfl
    | answer p x0 =>
      rw [hm] at hle
      simp only [step] at hle ⊢
      congr 1
      funext s i x
      split_ifs with h'
      · have := hle s i x _ (dite_eq_left h')
        rw [h ⟨s, h'.1⟩ i x (by rw [this]; simp)]
      · rfl

/-- pass probability of the string z under G: Π_s (fraction of right calls). -/
noncomputable def ppG (G : Orc n σ X J) (z : ∀ s, Z M n σ s) : ℝ :=
  ∏ s : Fin J, ((univ.filter fun i => G s i (E s i (z (s+1)).1) = (z (s+1)).2 i).card : ℝ) / n s

variable [Fintype X]
/-- claim at a stopping time: P is any event decided by the DBs up to time t1. -/
theorem stop_claim {δ τ : ℝ} (hτ : 0 < τ) (hD : WindowCondition M n σ C J δ τ)
    (z : ∀ s, Z M n σ s) (hz : ∀ s, (z (s+1)).1 = z s) (t0 t1 : ℕ)
    (hh : ∀ G : Orc n σ X J, Half (run A G t0) (run A G t1)) (P : (ℕ → DB n σ X) → Prop)
    (hloc : ∀ r r', (∀ t ≤ t1, r t = r' t) → P r → P r')
    (hP : ∀ r, P r → ¬ Phi C E (r t0) J (z J) + 74 ≤ C) :
    ((univ.filter fun G : Orc n σ X J => P (run A G) ∧ τ < ppG E G z).card : ℝ)
      ≤ δ * (univ.filter fun G : Orc n σ X J => P (run A G)).card := by
  let Ω := ∀ s : Fin J, Fin (n s) → Fin (2^σ s)
  let pt : ∀ s : Fin J, Fin (n s) → X := fun s i => E s i (z (s+1)).1
  let R : Orc n σ X J × Ω → Orc n σ X J × Ω := fun g =>
    (fun s i x => if x = pt s i ∧ (run A g.1 t1).ans s i x = none then g.2 s i else g.1 s i x,
     fun s i => if (run A g.1 t1).ans s i (pt s i) = none then g.1 s i (pt s i) else g.2 s i)
  have hR : ∀ g, ∀ t' ≤ t1, run A (R g).1 t' = run A g.1 t' := fun g =>
    adapted A g.1 _ t1 fun s i x hx => by simp only [R]; rw [ite_eq_right (fun h => hx h.2)]
  have hinv : Function.Involutive R := by
    intro g
    have e := hR g t1 le_rfl
    refine Prod.ext ?_ ?_
    · funext s i x
      show (if x = pt s i ∧ (run A (R g).1 t1).ans s i x = none then (R g).2 s i else (R g).1 s i x) = _
      rw [e]
      by_cases h : x = pt s i ∧ (run A g.1 t1).ans s i x = none
      · rw [ite_eq_left h]; obtain ⟨rfl, h⟩ := h; simp only [R]; rw [ite_eq_left h]
      · rw [ite_eq_right h]; simp only [R]; rw [ite_eq_right h]
    · funext s i
      show (if (run A (R g).1 t1).ans s i (pt s i) = none then (R g).1 s i (pt s i) else (R g).2 s i) = _
      rw [e]
      by_cases h : (run A g.1 t1).ans s i (pt s i) = none
      · rw [ite_eq_left h]; simp only [R]; rw [ite_eq_left (by simpa using h)]
      · rw [ite_eq_right h]; simp only [R]; rw [ite_eq_right h]
  let B : Orc n σ X J → Finset Ω := fun G => univ.filter fun ω => τ < CascadePassMoment.pp (fun s : Fin J => n s)
      (fun s => σ s) (fun s i => (run A G t1).ans s i (pt s i)) (fun s => (z (s+1)).2) ω
  have hc : (univ.filter fun G : Orc n σ X J => P (run A G) ∧ τ < ppG E G z).card
      * Fintype.card Ω ≤
      ∑ G ∈ univ.filter (fun G : Orc n σ X J => P (run A G)), (B G).card := by
    rw [← card_univ, ← card_product, ← card_sigma]
    apply card_le_card_of_injOn (fun g => ⟨(R g).1, (R g).2⟩)
    · intro g hg
      obtain ⟨h1, h2⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp hg)).1).2
      refine mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
      · exact hloc _ _ (fun t ht => (hR g t ht).symm) h1
      · refine h2.trans_le (le_of_eq ?_)
        simp only [hR g t1 le_rfl]
        unfold ppG CascadePassMoment.pp
        refine prod_congr rfl fun s _ => ?_
        congr 3
        refine filter_congr fun i _ => ?_
        have : ((run A g.1 t1).ans s i (pt s i)).getD ((R g).2 s i) = g.1 s i (pt s i) := by
          cases h : (run A g.1 t1).ans s i (pt s i) with
          | none => simp only [R]; rw [ite_eq_left h]; rfl
          | some y => exact run_cons A g.1 t1 s i _ y h
        simp only [this]; rfl
    · intro a _ b _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact hinv.injective (Prod.ext h.1 h.2)
  have hΩ : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ hΩ
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  rw [Nat.cast_mul, Nat.cast_sum] at hc'
  refine hc'.trans (le_trans (sum_le_card_nsmul _ _ (δ * Fintype.card Ω) fun G hG => ?_) ?_)
  · exact half_claim C E hτ hD (hh G) z hz (hP _ (mem_filter.mp hG).2)
  · rw [nsmul_eq_mul]; exact le_of_eq (by ring)

/-- union over an adapted family of at most L candidates. -/
lemma union_count {Ω ι : Type} [Fintype Ω] (I : Finset ι) (P bad : ι → Ω → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (L : ℕ) (h1 : ∀ i ∈ I, ((univ.filter fun G => P i G ∧ bad i G).card : ℝ)
      ≤ δ * (univ.filter fun G => P i G).card)
    (h2 : ∀ G, (I.filter fun i => P i G).card ≤ L) :
    ((univ.filter fun G => ∃ i ∈ I, P i G ∧ bad i G).card : ℝ) ≤ δ * (L * Fintype.card Ω) := by
  have a : (univ.filter fun G => ∃ i ∈ I, P i G ∧ bad i G).card
      ≤ ∑ i ∈ I, (univ.filter fun G => P i G ∧ bad i G).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro G hG
    obtain ⟨i, hi, h⟩ := (mem_filter.mp hG).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have b : ∑ i ∈ I, (univ.filter fun G => P i G).card ≤ L * Fintype.card Ω := by
    simp only [card_filter] at h2 ⊢
    rw [sum_comm, mul_comm, ← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun G _ => h2 G
  refine le_trans (Nat.cast_le.2 a) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hδ
  exact_mod_cast b

lemma mf {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := mem_filter

/-- **Window theorem, oracle part.** A runs N half-steps; at time t it commits the set com t (DB) of strings,
K distinct ones in total; the final DB pins ≤ L strings (by the pinning lemma, L = 16(Q+1)). ch z = the prefixes of z.
The probability over G that some committed z was unpinned at a time when β = E_*(z) had been asked
(in particular: when β was first asked) and has pp(z) > τ is at most (L+K)δ. -/
theorem window_oracle {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ) (hD : WindowCondition M n σ C J δ τ)
    (Es : Z M n σ J → X) (ch : Z M n σ J → ∀ s, Z M n σ s)
    (hch : ∀ z s, (ch z (s+1)).1 = ch z s) (hJ : ∀ z, ch z J = z)
    (N K L : ℕ) (com : ℕ → DB n σ X → Finset (Z M n σ J))
    (hK : ∀ G : Orc n σ X J, ((range (N+1)).biUnion fun t => com t (run A G t)).card ≤ K)
    (hL : ∀ G : Orc n σ X J, (univ.filter (pinned C E (run A G N) J Es)).card ≤ L) :
    pr (fun G : Orc n σ X J => ∃ t ≤ N, ∃ z ∈ com t (run A G t), ∃ t0 ≤ t,
      (run A G t0).star (Es z) ∧ ¬ pinned C E (run A G t0) J Es z ∧ τ < ppG E G (ch z))
      ≤ (L + K) * δ := by
  have u1 := union_count (Ω := Orc n σ X J) (range N ×ˢ (univ : Finset (Z M n σ J)))
    (fun i G => ¬ Phi C E (run A G i.1) J i.2 + 74 ≤ C ∧ pinned C E (run A G (i.1+1)) J Es i.2)
    (fun i G => τ < ppG E G (ch i.2)) δ hδ L
    (fun i _ => by
      convert stop_claim C E A hτ hD (ch i.2) (hch i.2) i.1 (i.1+1)
        (fun G => run_half A G i.1)
        (fun r => ¬ Phi C E (r i.1) J i.2 + 74 ≤ C ∧ pinned C E (r (i.1+1)) J Es i.2)
        (fun r r' e h => by rw [← e _ le_rfl, ← e i.1 (by omega)]; exact h)
        (fun r h => by rw [hJ]; exact h.1))
    (fun G => by
      refine le_trans (card_le_card_of_injOn (fun i => i.2) ?_ ?_) (hL G)
      · intro i hi
        obtain ⟨h1, h2⟩ := mf.mp (mem_coe.mp hi)
        have := mem_range.mp (mem_product.mp h1).1
        exact mem_coe.mpr (mf.mpr ⟨mem_univ _, pinned_mono C E (run_le A G this) J Es _ h2.2⟩)
      · intro a ha b hb hab
        have h1 := (mf.mp (mem_coe.mp ha)).2
        have h2 := (mf.mp (mem_coe.mp hb)).2
        simp only at hab
        refine Prod.ext ?_ hab
        rw [hab] at h1
        rcases lt_trichotomy a.1 b.1 with h | h | h
        · exact absurd (pinned_mono C E (run_le A G h) J Es _ h1.2).2 h2.1
        · exact h
        · exact absurd (pinned_mono C E (run_le A G h) J Es _ h2.2).2 h1.1)
  have u2 := union_count (Ω := Orc n σ X J) (range (N+1) ×ˢ (univ : Finset (Z M n σ J)))
    (fun i G => ¬ Phi C E (run A G i.1) J i.2 + 74 ≤ C ∧ i.2 ∈ com i.1 (run A G i.1) ∧
      ∀ t < i.1, i.2 ∉ com t (run A G t))
    (fun i G => τ < ppG E G (ch i.2)) δ hδ K
    (fun i _ => by
      convert stop_claim C E A hτ hD (ch i.2) (hch i.2) i.1 i.1
        (fun G => ⟨run_le A G le_rfl, (run A G i.1).ans_asked, none, fun _ _ _ h => absurd rfl h⟩)
        (fun r => ¬ Phi C E (r i.1) J i.2 + 74 ≤ C ∧ i.2 ∈ com i.1 (r i.1) ∧
          ∀ t < i.1, i.2 ∉ com t (r t))
        (fun r r' e h => ⟨e _ le_rfl ▸ h.1, e _ le_rfl ▸ h.2.1, fun t ht => e t ht.le ▸ h.2.2 t ht⟩)
        (fun r h => by rw [hJ]; exact h.1))
    (fun G => by
      refine le_trans ?_ (hK G)
      apply card_le_card_of_injOn (fun i => i.2)
      · intro i hi
        obtain ⟨h1, h2⟩ := mf.mp (mem_coe.mp hi)
        exact mem_coe.mpr (mem_biUnion.mpr ⟨i.1, (mem_product.mp h1).1, h2.2.1⟩)
      · intro a ha b hb hab
        have h1 := (mf.mp (mem_coe.mp ha)).2.2
        have h2 := (mf.mp (mem_coe.mp hb)).2.2
        simp only at hab
        refine Prod.ext ?_ hab
        rw [hab] at h1
        rcases lt_trichotomy a.1 b.1 with h | h | h
        · exact absurd h1.1 (h2.2 _ h)
        · exact h
        · exact absurd h2.1 (h1.2 _ h))
  have hΩ : (0:ℝ) < Fintype.card (Orc n σ X J) := by exact_mod_cast Fintype.card_pos
  unfold pr
  rw [div_le_iff₀ hΩ]
  refine le_trans ?_ ((add_le_add u1 u2).trans (le_of_eq (by ring)))
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro G hG
  obtain ⟨t, ht, z, hz, t0, h0, hs, hu, hp⟩ := (mf.mp hG).2
  rw [mem_union, mf, mf]
  by_cases hf : Phi C E (run A G t) J z + 74 ≤ C
  · left
    have hex : ∃ t, Phi C E (run A G t) J z + 74 ≤ C := ⟨t, hf⟩
    have a := Nat.find_spec hex
    have b := Nat.find_min' hex hf
    have c : t0 < Nat.find hex := by
      by_contra hc
      exact hu ⟨hs, le_trans (Nat.add_le_add_right
        (Phi_anti C E (run_le A G (not_lt.1 hc)) J z) _) a⟩
    obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := ⟨Nat.find hex - 1, by omega⟩
    refine ⟨mem_univ _, (r, z), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩,
      ⟨Nat.find_min hex (by omega), (run_le A G (by omega : t0 ≤ r + 1)).2.2 _ hs, hr ▸ a⟩, hp⟩
  · right
    have hex : ∃ t, z ∈ com t (run A G t) := ⟨t, hz⟩
    have b := Nat.find_min' hex hz
    exact ⟨mem_univ _, (Nat.find hex, z), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩,
      ⟨fun h => hf (le_trans (Nat.add_le_add_right (Phi_anti C E (run_le A G b) J z) _) h),
        Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩, hp⟩

/-- prefixes exist (non-vacuity of hch, hJ). -/
theorem exists_chain (J : ℕ) (z : Z M n σ J) :
    ∃ c : ∀ s, Z M n σ s, (∀ s, (c (s+1)).1 = c s) ∧ c J = z := by
  let mk : Fin (2^M) → (∀ s, Fin (n s) → Fin (2^σ s)) → ∀ s, Z M n σ s := fun u D s =>
    Nat.rec (motive := fun s => Z M n σ s) u (fun s z => (z, D s)) s
  suffices h : ∃ u D, mk u D J = z by
    obtain ⟨u, D, h⟩ := h; exact ⟨mk u D, fun _ => rfl, h⟩
  induction J with
  | zero => exact ⟨z, fun _ _ => ⟨0, by positivity⟩, rfl⟩
  | succ J ih =>
    obtain ⟨u, D, h⟩ := ih z.1
    refine ⟨u, Function.update D J z.2, ?_⟩
    have : ∀ s ≤ J, mk u (Function.update D J z.2) s = mk u D s := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih2 =>
        show (mk u _ s, Function.update D J z.2 s) = (mk u D s, D s)
        rw [ih2 (by omega), Function.update_of_ne (by omega)]
    show (mk u _ J, Function.update D J z.2 J) = z
    rw [this J le_rfl, h, Function.update_self]; rfl

omit [Fintype X] in
lemma Phi_congr (d d' : DB n σ X) : ∀ J, (∀ s < J, d.asked s = d'.asked s ∧ d.ans s = d'.ans s) →
    ∀ z, Phi C E d J z = Phi C E d' J z
  | 0, _, _ => rfl
  | J+1, h, z => by
    simp only [Phi, cov, cor, Phi_congr d d' J (fun s hs => h s (by omega)), (h J (by omega)).1,
      (h J (by omega)).2]

/-- number of asked points (labels (s,i), s < J, and *). -/
noncomputable def size (J : ℕ) (d : DB n σ X) : ℕ :=
  (univ.filter fun e : (Σ s : Fin J, Fin (n s)) × X => d.asked e.1.1 e.1.2 e.2).card
    + (univ.filter d.star).card

/-- link to the pinning lemma: outside the bad set of pinning_bound_concrete every DB pins ≤ 16(size+1) strings
(labels distinct across strata and from *, cut onto). -/
theorem good_pins {Lab Y : Type} (lab : ∀ s, Fin (n s) → Lab) (st : Lab)
    (cut : ∀ s, Y → Fin (2^σ s)) (hcut : ∀ s < J, Function.Surjective (cut s))
    (hlab : Function.Injective fun p : (Σ s : Fin J, Fin (n s)) => lab p.1 p.2)
    (hst : ∀ s < J, ∀ i, lab s i ≠ st) (Es : Z M n σ J → X)
    (good : ¬ ∃ S : Finset (Lab × X × Option Y),
      S.card ≤ 2^128 ∧ 16 * (S.card+1) < npinned 640 (ofSet lab st cut S) J (restrict E J, Es))
    (d : DB n σ X) (Q : ℕ) (hd : size J d ≤ Q) (hQ : Q ≤ 2^128) :
    (univ.filter (pinned 640 E d J Es)).card ≤ 16 * (Q + 1) := by
  let f : (Σ s : Fin J, Fin (n s)) × X → Lab × X × Option Y := fun e =>
    (lab e.1.1 e.1.2, e.2, (d.ans e.1.1 e.1.2 e.2).map (Function.surjInv (hcut e.1.1 e.1.1.2)))
  let S := (univ.filter fun e : (Σ s : Fin J, Fin (n s)) × X => d.asked e.1.1 e.1.2 e.2).image f
    ∪ (univ.filter d.star).image fun x => (st, x, none)
  have hS : S.card ≤ Q := ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)).trans hd
  have key : ∀ (s : Fin J) i x y, (lab s i, x, y) ∈ S ↔
      d.asked s i x ∧ (d.ans s i x).map (Function.surjInv (hcut s s.2)) = y := by
    intro s i x y
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨⟨p, x'⟩, he, h⟩ := mem_image.mp h
        simp only [f, Prod.mk.injEq] at h
        obtain ⟨h1, rfl, h3⟩ := h
        obtain rfl : p = ⟨s, i⟩ := hlab h1
        exact ⟨(mf.mp he).2, h3⟩
      · obtain ⟨x', _, h⟩ := mem_image.mp h
        exact absurd (Prod.ext_iff.1 h).1.symm (hst s s.2 i)
    · rintro ⟨h, rfl⟩
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(⟨s, i⟩, x), mf.mpr ⟨mem_univ _, h⟩, rfl⟩))
  have hP : ∀ z, Phi 640 E (ofSet lab st cut S) J z = Phi 640 E d J z := by
    refine Phi_congr 640 E _ _ J fun s hs => ⟨?_, ?_⟩
    · funext i x
      exact propext ⟨fun ⟨y, h⟩ => ((key ⟨s, hs⟩ i x y).1 h).1, fun h => ⟨_, (key ⟨s, hs⟩ i x _).2 ⟨h, rfl⟩⟩⟩
    · funext i x
      simp only [ofSet]
      split_ifs with h
      · have := ((key ⟨s, hs⟩ i x _).1 h.choose_spec).2
        obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 this
        rw [← e]; exact (congrArg some (Function.surjInv_eq (hcut s hs) a)).trans ha.symm
      · cases ha : d.ans s i x with
        | none => rfl
        | some a => exact absurd ⟨_, (key ⟨s, hs⟩ i x _).2 ⟨d.ans_asked _ _ _ _ ha, by
            show Option.map _ (d.ans s i x) = _
            rw [ha]; rfl⟩⟩ h
  have := not_lt.1 fun h => good ⟨S, hS.trans hQ, h⟩
  refine le_trans (card_le_card ?_) (this.trans (by omega))
  intro z hz
  obtain ⟨h1, h2⟩ := (mf.mp hz).2
  refine mf.mpr ⟨mem_univ _, ⟨none, mem_union.mpr (Or.inr (mem_image.mpr ⟨_, mf.mpr ⟨mem_univ _, h1⟩, rfl⟩))⟩, ?_⟩
  rw [PhiR_eq, hP]; exact h2

/-- non-vacuity of WindowCondition: M = 1000, C = 640, one call of 200 bits, δ = 2^-133, τ = 2^-64. -/
example : WindowCondition 1000 (fun _ => 1) (fun _ => 200) 640 1 ((1/2)^133) ((1/2)^64) := by
  intro T hT
  refine ⟨1, one_pos, fun c c' hc ho hw => ?_⟩
  have h0 : c 0 = 0 := by
    by_contra h
    have h1 : c 0 = 1 := by
      have : c 0 ≤ 1 := hc 0
      omega
    have h2 : supF 200 1 (c' 0) ≤ 200 := (supF_antitone 200 1 (Nat.zero_le _)).trans (by decide +kernel)
    have h3 : oF 1 = 4 := by decide +kernel
    interval_cases T <;> simp [window, base, h1, h3] at hw <;> omega
  rw [filter_true_of_mem (fun s _ => by omega)]
  simp [CascadePassMoment.binE, h0, sum_range_succ]
  norm_num

/-- z passes the check at coin c (one position per stratum). -/
def pass (G : Orc n σ X J) (z : ∀ s, Z M n σ s) (c : ∀ s : Fin J, Fin (n s)) : Prop :=
  ∀ s, G s (c s) (E s (c s) (z (s+1)).1) = (z (s+1)).2 (c s)

omit [Fintype X] in
lemma pr_pass (G : Orc n σ X J) (z : ∀ s, Z M n σ s) : pr (pass E G z) = ppG E G z := by
  unfold pr ppG
  have : univ.filter (pass E G z) = Fintype.piFinset fun s : Fin J =>
      univ.filter fun i => G s i (E s i (z (s+1)).1) = (z (s+1)).2 i := by
    ext c; simp [pass]
  rw [this, Fintype.card_piFinset, Fintype.card_pi, prod_div_distrib]; simp

lemma pr_fib {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (p : α × β → Prop) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a, pr (fun b => p (a, b)) ≤ ε) : pr p ≤ ε := by
  have := pr_prod p (fun _ => False) ε hε fun a _ => h a
  simpa [pr] using this

lemma pr_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    pr p = pr (fun a => p (e a)) := by
  rw [pr_eq, pr_eq, Fintype.card_congr e, ← e.sum_comp]

/-- **Window theorem with coins.** Nc commitments at times tm j ≤ N; coin j is fresh: moves before tm j and
batch j do not depend on it; K distinct strings are committed. Pr[some accepted batch holds a string unpinned at a time when its β had
been asked] ≤ (L+K)δ + Nc τ. -/
theorem window_bound {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ) (hD : WindowCondition M n σ C J δ τ)
    [Nonempty (∀ s : Fin J, Fin (n s))]
    (Es : Z M n σ J → X) (ch : Z M n σ J → ∀ s, Z M n σ s)
    (hch : ∀ z s, (ch z (s+1)).1 = ch z s) (hJ : ∀ z, ch z J = z)
    (N K L Nc : ℕ) (tm : Fin Nc → ℕ) (htm : ∀ j, tm j ≤ N)
    (A : (Fin Nc → ∀ s : Fin J, Fin (n s)) → ℕ → DB n σ X → Move n X)
    (com : (Fin Nc → ∀ s : Fin J, Fin (n s)) → Fin Nc → DB n σ X → Finset (Z M n σ J))
    (hA : ∀ j c c', (∀ i ≠ j, c i = c' i) → (∀ t < tm j, A c t = A c' t) ∧ com c j = com c' j)
    (hK : ∀ c (G : Orc n σ X J), (univ.biUnion fun j => com c j (run (A c) G (tm j))).card ≤ K)
    (hL : ∀ c (G : Orc n σ X J), (univ.filter (pinned C E (run (A c) G N) J Es)).card ≤ L) :
    pr (fun w : (Fin Nc → ∀ s : Fin J, Fin (n s)) × Orc n σ X J => ∃ j,
      (∃ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), ∃ t0 ≤ tm j,
        (run (A w.1) w.2 t0).star (Es z) ∧ ¬ pinned C E (run (A w.1) w.2 t0) J Es z) ∧
      ∀ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), pass E w.2 (ch z) (w.1 j))
      ≤ (L + K) * δ + Nc * τ := by
  let cm := fun c t d => (univ.filter fun j => tm j = t).biUnion fun j => com c j d
  let q : Option (Fin Nc) → (Fin Nc → ∀ s : Fin J, Fin (n s)) × Orc n σ X J → Prop := fun o w =>
    match o with
    | none => ∃ t ≤ N, ∃ z ∈ cm w.1 t (run (A w.1) w.2 t), ∃ t0 ≤ t,
      (run (A w.1) w.2 t0).star (Es z) ∧ ¬ pinned C E (run (A w.1) w.2 t0) J Es z ∧ τ < ppG E w.2 (ch z)
    | some j => (∃ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), ppG E w.2 (ch z) ≤ τ) ∧
      ∀ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), pass E w.2 (ch z) (w.1 j)
  refine le_trans (pr_union univ q _ ?_) ?_
  · rintro w ⟨j, ⟨z, hz, t0, h0, h1, h2⟩, hp⟩
    by_cases h : τ < ppG E w.2 (ch z)
    · exact ⟨none, mem_univ _, tm j, htm j, z,
        mem_biUnion.mpr ⟨j, mf.mpr ⟨mem_univ _, rfl⟩, hz⟩, t0, h0, h1, h2, h⟩
    · exact ⟨some j, mem_univ _, ⟨z, hz, not_lt.1 h⟩, hp⟩
  rw [Fintype.sum_option]
  apply add_le_add
  · refine pr_fib _ _ (by positivity) fun c => ?_
    refine window_oracle C E (A c) hδ hτ hD Es ch hch hJ N K L (cm c) (fun G => ?_) (hL c)
    refine le_trans (card_le_card fun z hz => ?_) (hK c G)
    obtain ⟨t, -, hz⟩ := mem_biUnion.mp hz
    obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨j, mem_univ _, (mf.mp hj).2 ▸ hz⟩
  · refine le_trans (sum_le_card_nsmul _ _ τ fun j _ => ?_) (by simp)
    let e0 := (Equiv.funSplitAt j (∀ s : Fin J, Fin (n s))).symm
    rw [pr_equiv (((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm).trans
      (e0.prodCongr (Equiv.refl (Orc n σ X J))))]
    refine pr_fib _ _ hτ.le fun ⟨r, G⟩ => ?_
    show pr (fun v => q (some j) (e0 (v, r), G)) ≤ τ
    have hind : ∀ v v', com (e0 (v, r)) j (run (A (e0 (v, r))) G (tm j))
        = com (e0 (v', r)) j (run (A (e0 (v', r))) G (tm j)) := by
      intro v v'
      obtain ⟨h1, h2⟩ := hA j (e0 (v, r)) (e0 (v', r)) (fun i hi => by simp [e0, hi])
      have : ∀ t ≤ tm j, run (A (e0 (v, r))) G t = run (A (e0 (v', r))) G t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih => simp only [run, ih (by omega), h1 t (by omega)]
      rw [h2, this _ le_rfl]
    by_cases h : ∃ v, q (some j) (e0 (v, r), G)
    · obtain ⟨v, ⟨z, hz, hl⟩, _⟩ := h
      refine le_trans (pr_mono (q := pass E G (ch z)) fun v' hv => ?_) ((pr_pass E G _).le.trans hl)
      have := hv.2 z (by
        show z ∈ com (e0 (v', r)) j (run (A (e0 (v', r))) G (tm j))
        rw [hind v' v]; exact hz)
      simpa [e0] using this
    · refine le_trans (pr_mono (q := fun _ => False) fun v hv => h ⟨v, hv⟩) ?_
      simpa [pr] using hτ.le

/-- **Window theorem at concrete parameters**: maps outside the bad set of pinning_bound_concrete, WindowCondition with δ = 2^-133,
τ = 2^-lam, at most Q ≤ 2^128 points asked and K distinct strings committed. -/
theorem window_bound_concrete (lam : ℕ) (hD : WindowCondition M n σ 640 J ((1/2)^133) ((1/2)^lam))
    [Nonempty (∀ s : Fin J, Fin (n s))] {Lab Y : Type} (lab : ∀ s, Fin (n s) → Lab) (st : Lab)
    (cut : ∀ s, Y → Fin (2^σ s)) (hcut : ∀ s < J, Function.Surjective (cut s))
    (hlab : Function.Injective fun p : (Σ s : Fin J, Fin (n s)) => lab p.1 p.2)
    (hst : ∀ s < J, ∀ i, lab s i ≠ st) (Es : Z M n σ J → X)
    (good : ¬ ∃ S : Finset (Lab × X × Option Y),
      S.card ≤ 2^128 ∧ 16 * (S.card+1) < npinned 640 (ofSet lab st cut S) J (restrict E J, Es))
    (ch : Z M n σ J → ∀ s, Z M n σ s)
    (hch : ∀ z s, (ch z (s+1)).1 = ch z s) (hJ : ∀ z, ch z J = z)
    (N Q K Nc : ℕ) (hQ : Q ≤ 2^128) (tm : Fin Nc → ℕ) (htm : ∀ j, tm j ≤ N)
    (A : (Fin Nc → ∀ s : Fin J, Fin (n s)) → ℕ → DB n σ X → Move n X)
    (com : (Fin Nc → ∀ s : Fin J, Fin (n s)) → Fin Nc → DB n σ X → Finset (Z M n σ J))
    (hA : ∀ j c c', (∀ i ≠ j, c i = c' i) → (∀ t < tm j, A c t = A c' t) ∧ com c j = com c' j)
    (hK : ∀ c (G : Orc n σ X J), (univ.biUnion fun j => com c j (run (A c) G (tm j))).card ≤ K)
    (hsz : ∀ c (G : Orc n σ X J), size J (run (A c) G N) ≤ Q) :
    (∀ c (G : Orc n σ X J), (univ.filter (pinned 640 E (run (A c) G N) J Es)).card ≤ 16 * (Q + 1)) ∧
    pr (fun w : (Fin Nc → ∀ s : Fin J, Fin (n s)) × Orc n σ X J => ∃ j,
      (∃ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), ∃ t0 ≤ tm j,
        (run (A w.1) w.2 t0).star (Es z) ∧ ¬ pinned 640 E (run (A w.1) w.2 t0) J Es z) ∧
      ∀ z ∈ com w.1 j (run (A w.1) w.2 (tm j)), pass E w.2 (ch z) (w.1 j))
      ≤ ((16 * (Q + 1) : ℕ) + K) * (1/2)^133 + Nc * (1/2)^lam :=
  have hL := fun c G => good_pins E lab st cut hcut hlab hst Es good _ _ (hsz c G) hQ
  ⟨hL, window_bound 640 E (by positivity) (by positivity) hD Es ch hch hJ N K _ Nc tm htm A com hA hK hL⟩

#print axioms window_bound_concrete
#print axioms cor_step
#print axioms half_claim
#print axioms run_half
#print axioms stop_claim
#print axioms window_oracle
#print axioms exists_chain
#print axioms good_pins
#print axioms window_bound
end SpotCheckBinding.CascadeBinding
