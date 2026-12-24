import Walking.Minicrypt.HeavyQueries.TimedGame
/-! Defines a probability-preserving swap of Bob's views between two compatible executions. Proves that when the
eavesdropper knows all shared and heavy queries, the next query is rarely both shared and unknown, and some fixed
guess matches Bob's key almost as often as Alice's does. -/
namespace QueryModel
open Classical
set_option linter.unusedSectionVars false
variable {Q A RA RB Λ K : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]

theorem lprod_mul {α : Type} (l : List α) (f g : α → Rat) :
    lprod l f * lprod l g = lprod l (fun a => f a * g a) := by
  induction l with
  | nil => simp [lprod]
  | cons a l ih => simp only [lprod, ← ih]; grind

theorem Randomness.mass_le_add (D : Randomness Q A RA RB) {p q r : Execution Q A RA RB → Prop}
    (h : ∀ ω, p ω → q ω ∨ r ω) : D.mass p ≤ D.mass q + D.mass r := by
  unfold Randomness.mass
  rw [← total_add]
  refine total_mono (fun ω => ?_)
  have h1 : ind (p ω) ≤ ind (q ω) + ind (r ω) :=
    Rat.le_trans (ind_mono (h ω)) (ind_or _ _)
  have := Rat.mul_le_mul_of_nonneg_left h1 (D.w_nonneg ω)
  grind

theorem Randomness.mass_false (D : Randomness Q A RA RB) {p : Execution Q A RA RB → Prop}
    (h : ∀ ω, ¬ p ω) : D.mass p = 0 := by
  unfold Randomness.mass
  rw [total_congr (ψ := fun _ => 0) (fun ω => by rw [ind_false (h ω)]; grind), total_zero]

theorem Randomness.mass_union (D : Randomness Q A RA RB) (l : List Q) (R : Q → Execution Q A RA RB → Prop)
    {c : Rat} (h : ∀ q, D.mass (R q) ≤ c) :
    D.mass (fun ω => ∃ q, q ∈ l ∧ R q ω) ≤ (l.length : Rat) * c := by
  induction l with
  | nil => rw [D.mass_false (by simp)]; simp
  | cons a l ih =>
    have h1 := D.mass_le_add (p := fun ω => ∃ q, q ∈ a :: l ∧ R q ω) (q := R a)
      (r := fun ω => ∃ q, q ∈ l ∧ R q ω) (by intro ω ⟨q, hq, hr⟩; grind)
    have h2 := h a
    have e : ((a :: l).length : Rat) = (l.length : Rat) + 1 := by simp
    rw [e]; grind

theorem len_bound {n k : Nat} {θ ε g : Rat} (hk : k ≤ n) (h0 : 0 ≤ θ) (hg : 0 ≤ g)
    (h : n * θ ≤ ε) : (k : Rat) * (θ * g) ≤ ε * g := by
  have h1 : (k : Rat) ≤ n := by exact_mod_cast hk
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 h0
  have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h2 h) hg
  grind

theorem cancel_mass {g x c y : Rat} (hx0 : 0 ≤ x) (hx : x ≤ g) (hy : 0 ≤ y)
    (h : c * g * x ≤ g * y) : c * x ≤ y := by
  by_cases hg : g = 0
  · have : x = 0 := by grind
    subst this; grind
  · have hp : 0 < g := by grind
    apply Rat.not_lt.1
    intro hlt
    have := Rat.mul_lt_mul_of_pos_left hlt hp
    grind

theorem exists_best {α K : Type} [h : Nonempty K] (l : List α) (s : α → K) (f : K → Rat) :
    ∃ k, ∀ a, a ∈ l → f (s a) ≤ f k := by
  induction l with
  | nil => obtain ⟨k⟩ := h; exact ⟨k, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases c : f (s a) ≤ f k
    · exact ⟨k, by grind⟩
    · exact ⟨s a, by grind⟩

namespace Game
variable {nA nB : Nat} (G : Game Q A RA RB Λ K nA nB) (D : Randomness Q A RA RB)

/-- Alice's queries in ω and Bob's in ω' meet only inside P. -/
def Comp (t : Nat) (P : List (Q × A)) (ω ω' : Execution Q A RA RB) : Prop :=
  ∀ q, q ∈ G.qa t ω → q ∈ G.qb t ω' → q ∈ P.map Prod.fst

def Dp (t : Nat) (m : Λ) (P : List (Q × A)) (ω ω' : Execution Q A RA RB) : Prop :=
  G.GoodView t m P ω ∧ G.GoodView t m P ω' ∧ G.Comp t P ω ω' ∧ G.Comp t P ω' ω

/-- Alice from ω, Bob from ω'. -/
noncomputable def mix (t : Nat) (ω ω' : Execution Q A RA RB) : Execution Q A RA RB :=
  (ω.1, ω'.2.1, fun q => if q ∈ G.qb t ω ∨ q ∈ G.qb t ω' then ω'.2.2 q else ω.2.2 q)

theorem Dp_symm {t m P} {ω ω' : Execution Q A RA RB} (h : G.Dp t m P ω ω') : G.Dp t m P ω' ω :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem mix_spec {t m P} {ω ω' : Execution Q A RA RB} (ht : t ≤ G.T) (h : G.Dp t m P ω ω') :
    G.Cell t m P (G.mix t ω ω') ∧
    G.qa t (G.mix t ω ω') = G.qa t ω ∧ G.qb t (G.mix t ω ω') = G.qb t ω' ∧
    (t < G.T → G.na t (G.mix t ω ω') = G.na t ω ∧ G.nb t (G.mix t ω ω') = G.nb t ω') ∧
    (t = G.T → G.sA (G.mix t ω ω') = G.sA ω ∧ G.sB (G.mix t ω ω') = G.sB ω') := by
  obtain ⟨⟨⟨hm, hP⟩, hg⟩, ⟨⟨hm', hP'⟩, _⟩, hc, _⟩ := h
  have agree : ∀ q, q ∈ P.map Prod.fst → ω'.2.2 q = ω.2.2 q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [hP p hp, hP' p hp]
  have g := G.glue t ω ω'
    (fun q => if q ∈ G.qb t ω ∨ q ∈ G.qb t ω' then ω'.2.2 q else ω.2.2 q) ht (hm.trans hm'.symm)
    (by
      intro q hq
      by_cases c : q ∈ G.qb t ω ∨ q ∈ G.qb t ω'
      · simp only [ite_eq_left c]
        rcases c with c | c
        · exact agree q (hg q hq c)
        · exact agree q (hc q hq c)
      · simp only [ite_eq_right c])
    (by intro q hq; simp only [ite_eq_left (Or.inr hq)])
  refine ⟨⟨g.1.trans hm, ?_⟩, g.2⟩
  intro p hp
  show (if _ then _ else _) = _
  split
  · exact hP' p hp
  · exact hP p hp

theorem mix_Dp {t m P} {ω ω' : Execution Q A RA RB} (ht : t ≤ G.T) (h : G.Dp t m P ω ω') :
    G.Dp t m P (G.mix t ω ω') (G.mix t ω' ω) := by
  obtain ⟨c1, a1, b1, _⟩ := G.mix_spec ht h
  obtain ⟨c2, a2, b2, _⟩ := G.mix_spec ht (G.Dp_symm h)
  obtain ⟨⟨_, hg⟩, ⟨_, hg'⟩, hc, hc'⟩ := h
  refine ⟨⟨c1, ?_⟩, ⟨c2, ?_⟩, ?_, ?_⟩
  · unfold Good; rw [a1, b1]; exact hc
  · unfold Good; rw [a2, b2]; exact hc'
  · unfold Comp; rw [a1, b2]; exact hg
  · unfold Comp; rw [a2, b1]; exact hg'

theorem mix_mix {t m P} {ω ω' : Execution Q A RA RB} (ht : t ≤ G.T) (h : G.Dp t m P ω ω') :
    G.mix t (G.mix t ω ω') (G.mix t ω' ω) = ω := by
  obtain ⟨_, _, b1, _⟩ := G.mix_spec ht h
  obtain ⟨_, _, b2, _⟩ := G.mix_spec ht (G.Dp_symm h)
  have e : G.mix t (G.mix t ω ω') (G.mix t ω' ω) = (ω.1, ω.2.1, fun q =>
      if q ∈ G.qb t (G.mix t ω ω') ∨ q ∈ G.qb t (G.mix t ω' ω) then (G.mix t ω' ω).2.2 q
      else (G.mix t ω ω').2.2 q) := rfl
  rw [e, b1, b2]
  obtain ⟨a, b, H⟩ := ω
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext q
  simp only [mix]
  grind

theorem mix_w (t : Nat) (ω ω' : Execution Q A RA RB) :
    D.w (G.mix t ω ω') * D.w (G.mix t ω' ω) = D.w ω * D.w ω' := by
  have e : lprod Enum.elems (fun q => D.answer q ((G.mix t ω ω').2.2 q))
      * lprod Enum.elems (fun q => D.answer q ((G.mix t ω' ω).2.2 q))
      = lprod Enum.elems (fun q => D.answer q (ω.2.2 q))
      * lprod Enum.elems (fun q => D.answer q (ω'.2.2 q)) := by
    rw [lprod_mul, lprod_mul]
    congr 1
    funext q
    simp only [mix]
    grind
  unfold Randomness.w
  have e1 : (G.mix t ω ω').1 = ω.1 := rfl
  have e2 : (G.mix t ω ω').2.1 = ω'.2.1 := rfl
  have e3 : (G.mix t ω' ω).1 = ω'.1 := rfl
  have e4 : (G.mix t ω' ω).2.1 = ω.2.1 := rfl
  rw [e1, e2, e3, e4]
  grind

noncomputable def pairs (t : Nat) (m : Λ) (P : List (Q × A))
    (F : Execution Q A RA RB → Execution Q A RA RB → Prop) : Rat :=
  total (fun p : Execution Q A RA RB × Execution Q A RA RB =>
    D.w p.1 * D.w p.2 * ind (G.Dp t m P p.1 p.2 ∧ F p.1 p.2))

theorem pairs_swap {t m P} (ht : t ≤ G.T) {F F' : Execution Q A RA RB → Execution Q A RA RB → Prop}
    (h : ∀ ω ω', G.Dp t m P ω ω' → (F (G.mix t ω ω') (G.mix t ω' ω) ↔ F' ω ω')) :
    G.pairs D t m P F' = G.pairs D t m P F := by
  let S : Execution Q A RA RB × Execution Q A RA RB → Execution Q A RA RB × Execution Q A RA RB :=
    fun p => if G.Dp t m P p.1 p.2 then (G.mix t p.1 p.2, G.mix t p.2 p.1) else p
  have hS : ∀ p, S (S p) = p := by
    intro p
    by_cases c : G.Dp t m P p.1 p.2
    · simp only [S, ite_eq_left c, ite_eq_left (G.mix_Dp ht c)]
      rw [G.mix_mix ht c, G.mix_mix ht (G.Dp_symm c)]
    · simp only [S, ite_eq_right c]
  unfold pairs
  rw [← total_invol S hS (fun p => D.w p.1 * D.w p.2 * ind (G.Dp t m P p.1 p.2 ∧ F p.1 p.2))]
  refine total_congr (fun p => ?_)
  by_cases c : G.Dp t m P p.1 p.2
  · simp only [S, ite_eq_left c]
    rw [G.mix_w D]
    congr 1
    exact ind_congr ⟨fun x => ⟨G.mix_Dp ht c, (h _ _ c).2 x.2⟩, fun x => ⟨c, (h _ _ c).1 x.2⟩⟩
  · simp only [S, ite_eq_right c]
    rw [ind_false (fun x => c x.1), ind_false (fun x => c x.1)]

theorem pairs_fst {t m P} (F : Execution Q A RA RB → Execution Q A RA RB → Prop) :
    G.pairs D t m P F
      = total (fun ω => D.w ω * D.mass (fun ω' => G.Dp t m P ω ω' ∧ F ω ω')) := by
  unfold pairs Randomness.mass
  rw [total_prod]
  refine total_congr (fun ω => ?_)
  rw [← total_mul]
  exact total_congr (fun ω' => by grind)

theorem pairs_snd {t m P} (F : Execution Q A RA RB → Execution Q A RA RB → Prop) :
    G.pairs D t m P F
      = total (fun ω' => D.w ω' * D.mass (fun ω => G.Dp t m P ω ω' ∧ F ω ω')) := by
  unfold pairs Randomness.mass
  rw [total_prod, total_swap]
  refine total_congr (fun ω => ?_)
  rw [← total_mul]
  exact total_congr (fun ω' => by grind)

theorem sum_le {f : Execution Q A RA RB → Rat} {c : Rat} {Y : Execution Q A RA RB → Prop}
    (h : ∀ ω, f ω ≤ c * ind (Y ω)) : total (fun ω => D.w ω * f ω) ≤ c * D.mass Y := by
  unfold Randomness.mass
  rw [← total_mul]
  refine total_mono (fun ω => ?_)
  have := Rat.mul_le_mul_of_nonneg_left (h ω) (D.w_nonneg ω)
  grind

theorem le_sum {f : Execution Q A RA RB → Rat} {c : Rat} {Y : Execution Q A RA RB → Prop}
    (h : ∀ ω, c * ind (Y ω) ≤ f ω) : c * D.mass Y ≤ total (fun ω => D.w ω * f ω) := by
  unfold Randomness.mass
  rw [← total_mul]
  refine total_mono (fun ω => ?_)
  have := Rat.mul_le_mul_of_nonneg_left (h ω) (D.w_nonneg ω)
  grind

theorem partners {θA θB ε : Rat} (h0A : 0 ≤ θA) (h0B : 0 ≤ θB) (hA : nB * θA ≤ ε)
    (hB : nA * θB ≤ ε) {t : Nat} (ht : t ≤ G.T) {m : Λ} {P : List (Q × A)}
    (hl : G.Light D θA θB t m P) {ω : Execution Q A RA RB} (hω : G.GoodView t m P ω) :
    (1 - 2 * ε) * D.mass (G.GoodView t m P) ≤ D.mass (fun ω' => G.Dp t m P ω ω') := by
  have hg := D.mass_nonneg (G.GoodView t m P)
  have u1 := D.mass_union (G.qa t ω)
    (fun q ω' => q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qb t ω')
    (c := θB * D.mass (G.GoodView t m P)) (fun q => by
      by_cases c : q ∈ P.map Prod.fst
      · rw [D.mass_false (fun _ x => x.1 c)]; exact Rat.mul_nonneg h0B hg
      · exact Rat.le_trans (D.mass_mono (fun _ x => x.2)) (hl q c).2)
  have u2 := D.mass_union (G.qb t ω)
    (fun q ω' => q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qa t ω')
    (c := θA * D.mass (G.GoodView t m P)) (fun q => by
      by_cases c : q ∈ P.map Prod.fst
      · rw [D.mass_false (fun _ x => x.1 c)]; exact Rat.mul_nonneg h0A hg
      · exact Rat.le_trans (D.mass_mono (fun _ x => x.2)) (hl q c).1)
  have v1 := len_bound (G.qa_len t ω ht) h0B hg hB
  have v2 := len_bound (G.qb_len t ω ht) h0A hg hA
  have s1 := D.mass_le_add (p := G.GoodView t m P) (q := fun ω' => G.Dp t m P ω ω')
    (r := fun ω' => (∃ q, q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qb t ω') ∨
      (∃ q, q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qa t ω')) (by
      intro ω' h'
      by_cases c1 : G.Comp t P ω ω'
      · by_cases c2 : G.Comp t P ω' ω
        · exact Or.inl ⟨hω, h', c1, c2⟩
        · unfold Comp at c2; grind
      · unfold Comp at c1; grind)
  have s2 := D.mass_le_add (fun ω' (x :
      (∃ q, q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qb t ω') ∨
      (∃ q, q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst ∧ G.GoodView t m P ω' ∧ q ∈ G.qa t ω')) => x)
  grind

theorem pairs_lower {θA θB ε : Rat} (h0A : 0 ≤ θA) (h0B : 0 ≤ θB) (hA : nB * θA ≤ ε)
    (hB : nA * θB ≤ ε) {t : Nat} (ht : t ≤ G.T) {m : Λ} {P : List (Q × A)}
    (hl : G.Light D θA θB t m P) (X : Execution Q A RA RB → Prop) :
    (1 - 2 * ε) * D.mass (G.GoodView t m P) * D.mass (fun ω => G.GoodView t m P ω ∧ X ω)
      ≤ G.pairs D t m P (fun ω _ => X ω) := by
  rw [pairs_fst]
  refine le_sum D (fun ω => ?_)
  by_cases c : G.GoodView t m P ω ∧ X ω
  · rw [ind_true c, Rat.mul_one]
    exact Rat.le_trans (G.partners D h0A h0B hA hB ht hl c.1)
      (D.mass_mono (fun _ x => ⟨x, c.2⟩))
  · rw [ind_false c, Rat.mul_zero]; exact D.mass_nonneg _

theorem fail_B {θA θB ε : Rat} (h0A : 0 ≤ θA) (h0B : 0 ≤ θB) (hA : nB * θA ≤ ε) (hB : nA * θB ≤ ε)
    {t : Nat} (ht : t < G.T) (m : Λ) (P : List (Q × A)) (hl : G.Light D θA θB t m P) :
    (1 - 2 * ε) * D.mass (fun ω => G.GoodView t m P ω ∧
        ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst)
      ≤ θA * D.mass (fun ω => G.GoodView t m P ω ∧ G.nb t ω ≠ none) := by
  have hg := D.mass_nonneg (G.GoodView t m P)
  have h1 := G.pairs_lower D h0A h0B hA hB (Nat.le_of_lt ht) hl
    (fun ω => ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst)
  rw [G.pairs_swap D (Nat.le_of_lt ht)
    (F := fun ω ω' => ∃ q, G.nb t ω' = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst) (by
      intro ω ω' h
      have s1 := G.mix_spec (Nat.le_of_lt ht) h
      have s2 := G.mix_spec (Nat.le_of_lt ht) (G.Dp_symm h)
      rw [s1.2.1, (s2.2.2.2.1 ht).2]), pairs_snd] at h1
  have h2 := sum_le D (f := fun ω' => D.mass (fun ω => G.Dp t m P ω ω' ∧
      ∃ q, G.nb t ω' = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst))
    (c := θA * D.mass (G.GoodView t m P)) (Y := fun ω => G.GoodView t m P ω ∧ G.nb t ω ≠ none) (by
      intro ω'
      by_cases c : G.GoodView t m P ω' ∧ ∃ q, G.nb t ω' = some q ∧ q ∉ P.map Prod.fst
      · obtain ⟨c1, q, hq, hn⟩ := c
        rw [ind_true ⟨c1, by simp [hq]⟩, Rat.mul_one]
        refine Rat.le_trans (D.mass_mono ?_) (hl q hn).1
        intro ω ⟨hd, q', e, hm, _⟩
        rw [hq] at e; cases e
        exact ⟨hd.1, hm⟩
      · rw [D.mass_false (fun ω ⟨hd, q, e, _, hn⟩ => c ⟨hd.2.1, q, e, hn⟩)]
        exact Rat.mul_nonneg (Rat.mul_nonneg h0A hg) (ind_nonneg _))
  refine cancel_mass (g := D.mass (G.GoodView t m P)) (D.mass_nonneg _) (D.mass_mono (fun _ x => x.1))
    (Rat.mul_nonneg h0A (D.mass_nonneg _)) ?_
  grind

theorem fail_A {θA θB ε : Rat} (h0A : 0 ≤ θA) (h0B : 0 ≤ θB) (hA : nB * θA ≤ ε) (hB : nA * θB ≤ ε)
    {t : Nat} (ht : t < G.T) (m : Λ) (P : List (Q × A)) (hl : G.Light D θA θB t m P) :
    (1 - 2 * ε) * D.mass (fun ω => G.GoodView t m P ω ∧
        ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst)
      ≤ θB * D.mass (fun ω => G.GoodView t m P ω ∧ G.na t ω ≠ none) := by
  have hg := D.mass_nonneg (G.GoodView t m P)
  have h1 := G.pairs_lower D h0A h0B hA hB (Nat.le_of_lt ht) hl
    (fun ω => ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst)
  rw [G.pairs_swap D (Nat.le_of_lt ht)
    (F := fun ω ω' => ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω' ∧ q ∉ P.map Prod.fst) (by
      intro ω ω' h
      have s1 := G.mix_spec (Nat.le_of_lt ht) h
      have s2 := G.mix_spec (Nat.le_of_lt ht) (G.Dp_symm h)
      rw [s2.2.2.1, (s1.2.2.2.1 ht).1]), pairs_fst] at h1
  have h2 := sum_le D (f := fun ω => D.mass (fun ω' => G.Dp t m P ω ω' ∧
      ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω' ∧ q ∉ P.map Prod.fst))
    (c := θB * D.mass (G.GoodView t m P)) (Y := fun ω => G.GoodView t m P ω ∧ G.na t ω ≠ none) (by
      intro ω'
      by_cases c : G.GoodView t m P ω' ∧ ∃ q, G.na t ω' = some q ∧ q ∉ P.map Prod.fst
      · obtain ⟨c1, q, hq, hn⟩ := c
        rw [ind_true ⟨c1, by simp [hq]⟩, Rat.mul_one]
        refine Rat.le_trans (D.mass_mono ?_) (hl q hn).2
        intro ω ⟨hd, q', e, hm, _⟩
        rw [hq] at e; cases e
        exact ⟨hd.2.1, hm⟩
      · rw [D.mass_false (fun ω ⟨hd, q, e, _, hn⟩ => c ⟨hd.1, q, e, hn⟩)]
        exact Rat.mul_nonneg (Rat.mul_nonneg h0B hg) (ind_nonneg _))
  refine cancel_mass (g := D.mass (G.GoodView t m P)) (D.mass_nonneg _) (D.mass_mono (fun _ x => x.1))
    (Rat.mul_nonneg h0B (D.mass_nonneg _)) ?_
  grind

theorem guess [Nonempty K] {θA θB ε : Rat} (h0A : 0 ≤ θA) (h0B : 0 ≤ θB) (hA : nB * θA ≤ ε)
    (hB : nA * θB ≤ ε) (m : Λ) (P : List (Q × A)) (hl : G.Light D θA θB G.T m P) :
    ∃ k : K, (1 - 2 * ε) * D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω)
      ≤ D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sB ω = k) := by
  obtain ⟨k, hk⟩ := exists_best (Enum.elems (α := Execution Q A RA RB)) G.sA
    (fun k => D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sB ω = k))
  refine ⟨k, ?_⟩
  have h1 := G.pairs_lower D h0A h0B hA hB (Nat.le_refl _) hl (fun ω => G.sA ω = G.sB ω)
  rw [G.pairs_swap D (Nat.le_refl _) (F := fun ω ω' => G.sA ω = G.sB ω') (by
      intro ω ω' h
      have s1 := G.mix_spec (Nat.le_refl _) h
      have s2 := G.mix_spec (Nat.le_refl _) (G.Dp_symm h)
      rw [(s1.2.2.2.2 rfl).1, (s2.2.2.2.2 rfl).2]), pairs_fst] at h1
  have h2 := sum_le D (f := fun ω => D.mass (fun ω' => G.Dp G.T m P ω ω' ∧ G.sA ω = G.sB ω'))
    (c := D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sB ω = k)) (Y := G.GoodView G.T m P) (by
      intro ω
      by_cases c : G.GoodView G.T m P ω
      · rw [ind_true c, Rat.mul_one]
        exact Rat.le_trans (D.mass_mono (fun _ x => ⟨x.1.2.1, x.2.symm⟩)) (hk ω (Enum.complete ω))
      · rw [D.mass_false (fun _ x => c x.1.1)]
        exact Rat.mul_nonneg (D.mass_nonneg _) (ind_nonneg _))
  refine cancel_mass (g := D.mass (G.GoodView G.T m P)) (D.mass_nonneg _) (D.mass_mono (fun _ x => x.1))
    (D.mass_nonneg _) ?_
  grind

end Game
end QueryModel
