import Walking.Minicrypt.HeavyQueries.FixedThreshold
/-! Defines an eavesdropper that asks heavy queries, with thresholds that depend on its remaining query budget. Proves
that it stays within budget and finds Bob's key with probability at least the agreement probability minus an
explicit loss. -/
namespace QueryModel
open Classical
set_option linter.unusedSectionVars false
variable {Q A RA RB Λ K : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]

/-- The constants of the analysis, indexed by the remaining budget k. -/
structure Thresholds (nA nB : Nat) where
  ε : Nat → Rat
  θA : Nat → Rat
  θB : Nat → Rat
  cA : Nat → Rat
  cB : Nat → Rat
  dA : Nat → Rat
  dB : Nat → Rat
  lam : Nat → Rat
  u : Nat → Rat
  v : Nat → Rat
  J : Nat → Rat
  ε0 : ∀ k, 0 ≤ ε k
  ε1 : ∀ k, 0 < 1 - 2 * ε k
  θA0 : ∀ k, 0 ≤ θA k
  θB0 : ∀ k, 0 ≤ θB k
  hA : ∀ k, nB * θA k ≤ ε k
  hB : ∀ k, nA * θB k ≤ ε k
  cA0 : ∀ k, 0 ≤ cA k
  cB0 : ∀ k, 0 ≤ cB k
  J0 : ∀ k, 0 ≤ J k
  hJ : ∀ k, 1 + v k - u k ≤ J k
  hcA : ∀ k, θA k * J k ≤ cA k * (1 - 2 * ε k)
  hcB : ∀ k, θB k * J k ≤ cB k * (1 - 2 * ε k)
  dA0 : ∀ k, 0 ≤ dA k
  dB0 : ∀ k, 0 ≤ dB k
  lam0 : ∀ k, 0 ≤ lam k
  hdA : ∀ k, lam k ≤ dA k * θA (k + 1)
  hdB : ∀ k, lam k ≤ dB k * θB (k + 1)
  mcA : ∀ k, cA (k + 1) ≤ cA k
  mcB : ∀ k, cB (k + 1) ≤ cB k
  mdA : ∀ k, dA (k + 1) ≤ dA k
  mdB : ∀ k, dB (k + 1) ≤ dB k
  v0 : ∀ k, 0 ≤ v k
  hv : ∀ k, v k + ((cA k - cA (k + 1)) * nB + (cB k - cB (k + 1)) * nA
    + (dA k - dA (k + 1)) * nA + (dB k - dB (k + 1)) * nB) ≤ v (k + 1)
  hu : ∀ k, u k - u (k + 1) + ((cA k - cA (k + 1)) * nB + (cB k - cB (k + 1)) * nA
    + (dA k - dA (k + 1)) * nA + (dB k - dB (k + 1)) * nB) ≤ lam k
  hue : ∀ k, 2 * ε k ≤ u k
  hu0 : 1 ≤ u 0 ∨ ((nA = 0 ∨ 1 ≤ θA 0) ∧ (nB = 0 ∨ 1 ≤ θB 0))

namespace Game
variable {nA nB : Nat} (G : Game Q A RA RB Λ K nA nB) (D : Randomness Q A RA RB) (c : Thresholds nA nB)
  (k0 : K)

def HeavyT (k t : Nat) (m : Λ) (P : List (Q × A)) (q : Q) : Prop :=
  q ∉ P.map Prod.fst ∧
  (c.θA k * D.mass (G.GoodView t m P) < D.mass (fun ω => G.GoodView t m P ω ∧ q ∈ G.qa t ω) ∨
   c.θB k * D.mass (G.GoodView t m P) < D.mass (fun ω => G.GoodView t m P ω ∧ q ∈ G.qb t ω))

theorem light_of_not_heavyT {k t : Nat} {m : Λ} {P : List (Q × A)}
    (h : ¬ ∃ q, G.HeavyT D c k t m P q) : G.Light D (c.θA k) (c.θB k) t m P := by
  intro q hq
  constructor
  · exact Rat.not_lt.1 (fun hl => h ⟨q, hq, Or.inl hl⟩)
  · exact Rat.not_lt.1 (fun hl => h ⟨q, hq, Or.inr hl⟩)

/-- Ask heavy queries while there are any; give up when the budget is spent. -/
noncomputable def learnT (cont : Nat → List (Q × A) → QueryTree Q A K) (t : Nat) (m : Λ) :
    Nat → List (Q × A) → QueryTree Q A K
  | 0, P => if ∃ q, G.HeavyT D c 0 t m P q then .ret k0 else cont 0 P
  | k + 1, P =>
    if h : ∃ q, G.HeavyT D c (k + 1) t m P q then
      .ask (choose h) (fun y => learnT cont t m k ((choose h, y) :: P))
    else cont (k + 1) P

def BestT (j : Nat) (m : Λ) (P : List (Q × A)) (k : K) : Prop :=
  (1 - 2 * c.ε j) * D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω)
      ≤ D.mass (fun ω => G.GoodView G.T m P ω ∧ G.sB ω = k)

noncomputable def bestT (j : Nat) (m : Λ) (P : List (Q × A)) : K :=
  if h : ∃ k, G.BestT D c j m P k then choose h else k0

/-- Eve with r time steps left. -/
noncomputable def eveT (x : Λ) : Nat → Nat → List (Q × A) → QueryTree Q A K
  | 0 => G.learnT D c k0 (fun j P => .ret (G.bestT D c k0 j (G.pub G.T x) P)) G.T (G.pub G.T x)
  | r + 1 => G.learnT D c k0 (eveT x r) (G.T - (r + 1)) (G.pub (G.T - (r + 1)) x)

theorem learn_lenT (cont : Nat → List (Q × A) → QueryTree Q A K) (t : Nat) (m : Λ) (H : Q → A)
    (hc : ∀ k P, ((cont k P).log H).length ≤ k) :
    ∀ k P, ((G.learnT D c k0 cont t m k P).log H).length ≤ k := by
  intro k
  induction k with
  | zero => intro P; unfold learnT; split
            · simp [QueryTree.log]
            · exact hc 0 P
  | succ k ih =>
    intro P; unfold learnT; split
    · simp only [QueryTree.log, List.length_cons]; exact Nat.succ_le_succ (ih _)
    · exact hc _ P

theorem eve_lenT (x : Λ) (H : Q → A) :
    ∀ r k P, ((G.eveT D c k0 x r k P).log H).length ≤ k := by
  intro r
  induction r with
  | zero => exact G.learn_lenT D c k0 _ _ _ H (fun k P => by simp [QueryTree.log])
  | succ r ih => exact G.learn_lenT D c k0 _ _ _ H ih

/-- The part of the potential that is never negative. -/
noncomputable def slackT (k t : Nat) (S : List Q) (ω : Execution Q A RA RB) : Rat :=
  c.cA k * ((nB : Rat) - ((G.qb t ω).length : Nat)) + c.cB k * ((nA : Rat) - ((G.qa t ω).length : Nat))
    + c.dA k * (fr (G.qa G.T ω) S : Nat) + c.dB k * (fr (G.qb G.T ω) S : Nat)

theorem slack_nonnegT (k : Nat) {t : Nat} (ht : t ≤ G.T) (S : List Q) (ω : Execution Q A RA RB) :
    0 ≤ G.slackT c k t S ω := by
  have h1 : (((G.qb t ω).length : Nat) : Rat) ≤ nB := by exact_mod_cast G.qb_len t ω ht
  have h2 : (((G.qa t ω).length : Nat) : Rat) ≤ nA := by exact_mod_cast G.qa_len t ω ht
  have h3 : (0 : Rat) ≤ (fr (G.qa G.T ω) S : Nat) := by exact_mod_cast Nat.zero_le _
  have h4 : (0 : Rat) ≤ (fr (G.qb G.T ω) S : Nat) := by exact_mod_cast Nat.zero_le _
  have a1 := Rat.mul_nonneg (c.cA0 k) (show 0 ≤ (nB : Rat) - ((G.qb t ω).length : Nat) by grind)
  have a2 := Rat.mul_nonneg (c.cB0 k) (show 0 ≤ (nA : Rat) - ((G.qa t ω).length : Nat) by grind)
  have a3 := Rat.mul_nonneg (c.dA0 k) h3
  have a4 := Rat.mul_nonneg (c.dB0 k) h4
  unfold slackT; grind

theorem slack_step (k : Nat) {t : Nat} (S : List Q) (ω : Execution Q A RA RB) :
    G.slackT c k t S ω ≤ G.slackT c (k + 1) t S ω
      + ((c.cA k - c.cA (k + 1)) * nB + (c.cB k - c.cB (k + 1)) * nA
        + (c.dA k - c.dA (k + 1)) * nA + (c.dB k - c.dB (k + 1)) * nB) := by
  have h1 : (0 : Rat) ≤ ((G.qb t ω).length : Nat) := by exact_mod_cast Nat.zero_le _
  have h2 : (0 : Rat) ≤ ((G.qa t ω).length : Nat) := by exact_mod_cast Nat.zero_le _
  have h3 : ((fr (G.qa G.T ω) S : Nat) : Rat) ≤ nA := by
    exact_mod_cast Nat.le_trans (fr_le _ _) (G.qa_len _ ω (Nat.le_refl _))
  have h4 : ((fr (G.qb G.T ω) S : Nat) : Rat) ≤ nB := by
    exact_mod_cast Nat.le_trans (fr_le _ _) (G.qb_len _ ω (Nat.le_refl _))
  have a1 := Rat.mul_nonneg (show 0 ≤ c.cA k - c.cA (k + 1) by have := c.mcA k; grind) h1
  have a2 := Rat.mul_nonneg (show 0 ≤ c.cB k - c.cB (k + 1) by have := c.mcB k; grind) h2
  have a3 := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ c.dA k - c.dA (k + 1) by have := c.mdA k; grind)
  have a4 := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ c.dB k - c.dB (k + 1) by have := c.mdB k; grind)
  unfold slackT; grind

theorem not_heavy0 {t : Nat} (ht : t ≤ G.T) {m : Λ} {P : List (Q × A)} {q : Q}
    (h : (nA = 0 ∨ 1 ≤ c.θA 0) ∧ (nB = 0 ∨ 1 ≤ c.θB 0)) : ¬ G.HeavyT D c 0 t m P q := by
  intro hq
  have hg := D.mass_nonneg (G.GoodView t m P)
  have z : D.mass (fun _ => False) = 0 := by
    unfold Randomness.mass
    rw [total_congr (ψ := fun _ => 0) (fun a => by rw [ind_false (fun h => h)]; grind), total_zero]
  rcases hq.2 with hh | hh
  · rcases h.1 with e | e
    · have := D.mass_mono (p := fun ω => G.GoodView t m P ω ∧ q ∈ G.qa t ω) (q := fun _ => False)
        (fun ω h => by
          have l := G.qa_len t ω ht
          have := List.length_pos_of_mem h.2
          omega)
      have := Rat.mul_nonneg (c.θA0 0) hg
      grind
    · have := D.mass_mono (p := fun ω => G.GoodView t m P ω ∧ q ∈ G.qa t ω) (q := G.GoodView t m P) (fun ω h => h.1)
      have := Rat.mul_le_mul_of_nonneg_right e hg
      grind
  · rcases h.2 with e | e
    · have := D.mass_mono (p := fun ω => G.GoodView t m P ω ∧ q ∈ G.qb t ω) (q := fun _ => False)
        (fun ω h => by
          have l := G.qb_len t ω ht
          have := List.length_pos_of_mem h.2
          omega)
      have := Rat.mul_nonneg (c.θB0 0) hg
      grind
    · have := D.mass_mono (p := fun ω => G.GoodView t m P ω ∧ q ∈ G.qb t ω) (q := G.GoodView t m P) (fun ω h => h.1)
      have := Rat.mul_le_mul_of_nonneg_right e hg
      grind

noncomputable def phiT (t k : Nat) (S : List Q) (Z : Execution Q A RA RB → Prop)
    (out : Execution Q A RA RB → K) (ω : Execution Q A RA RB) : Rat :=
  ind (out ω = G.sB ω) - ind (Z ω ∧ G.sA ω = G.sB ω)
    + c.u k * ind (Z ω) + c.v k * (1 - ind (Z ω)) + G.slackT c k t S ω

noncomputable def PotT (t : Nat) (m : Λ) (k : Nat) (P : List (Q × A))
    (Z : Execution Q A RA RB → Prop) (out : Execution Q A RA RB → K) : Rat :=
  D.wsum (fun ω => ind (G.Cell t m P ω) * G.phiT c t k (P.map Prod.fst) Z out ω)

theorem Pot_congrT {t : Nat} {m : Λ} {k : Nat} {P : List (Q × A)} {Z : Execution Q A RA RB → Prop}
    {o o' : Execution Q A RA RB → K} (h : ∀ ω, G.Cell t m P ω → o ω = o' ω) :
    G.PotT D c t m k P Z o = G.PotT D c t m k P Z o' := by
  unfold PotT; congr 1; funext ω
  by_cases hc : G.Cell t m P ω
  · unfold phiT; rw [h ω hc]
  · simp [ind_false hc]

theorem learn_okT {t : Nat} (ht : t ≤ G.T) (m : Λ) (cont : Λ → Nat → List (Q × A) → QueryTree Q A K)
    (Z : Execution Q A RA RB → Prop)
    (hc : ∀ k P, G.Light D (c.θA k) (c.θB k) t m P → G.Tracked t m P Z →
      0 ≤ G.PotT D c t m k P Z (fun ω => (cont (G.tr ω) k P).run ω.2.2)) :
    ∀ k P, G.Tracked t m P Z →
      0 ≤ G.PotT D c t m k P Z (fun ω => (G.learnT D c k0 (cont (G.tr ω)) t m k P).run ω.2.2) := by
  intro k
  induction k with
  | zero =>
    intro P hZ
    by_cases h : ∃ q, G.HeavyT D c 0 t m P q
    · refine D.wsum_nonneg (fun ω => Rat.mul_nonneg (ind_nonneg _) ?_)
      have s := G.slack_nonnegT c 0 ht (P.map Prod.fst) ω
      have : 1 ≤ c.u 0 := c.hu0.resolve_right (fun h0 => by
        obtain ⟨q, hq⟩ := h; exact G.not_heavy0 D c ht h0 hq)
      have := c.v0 0
      unfold phiT ind
      split <;> split <;> split <;> grind
    · simp only [learnT, ite_eq_right h]
      exact hc 0 P (G.light_of_not_heavyT D c h) hZ
  | succ k ih =>
    intro P hZ
    by_cases h : ∃ q, G.HeavyT D c (k + 1) t m P q
    · simp only [learnT, dite_eq_left h, QueryTree.run]
      have hq := choose_spec h
      generalize choose h = q at hq ⊢
      let out : Execution Q A RA RB → K := fun ω =>
        (G.learnT D c k0 (cont (G.tr ω)) t m k ((q, ω.2.2 q) :: P)).run ω.2.2
      have h1 : 0 ≤ D.wsum (fun ω => ind (G.Cell t m P ω) *
          G.phiT c t k (q :: P.map Prod.fst) Z out ω) := by
        refine D.wsum_cells (fun ω => ω.2.2 q) _ (fun y => ?_)
        have hT : G.Tracked t m ((q, y) :: P) Z := fun ω hz hcell x h1 h2 =>
          List.mem_cons_of_mem _ (hZ ω hz ⟨hcell.1, fun p hp => hcell.2 p (List.mem_cons_of_mem _ hp)⟩ x h1 h2)
        have := ih ((q, y) :: P) hT
        rw [G.Pot_congrT D c (o' := out) (fun ω hcell => by
          have : ω.2.2 q = y := hcell.2 (q, y) (by simp)
          simp only [out, this])] at this
        refine Rat.le_trans this (D.wsum_mono (fun ω => rle_of_eq ?_))
        have e : ind (G.Cell t m ((q, y) :: P) ω) = ind (ω.2.2 q = y) * ind (G.Cell t m P ω) := by
          have : G.Cell t m ((q, y) :: P) ω ↔ (ω.2.2 q = y ∧ G.Cell t m P ω) := by
            unfold Cell; simp only [List.forall_mem_cons]; grind
          rw [ind_congr this]; unfold ind; grind
        rw [e, Rat.mul_assoc]; rfl
      have hTe : t + (G.T - t) = G.T := by omega
      have key : ∀ (d : Rat) (p : Execution Q A RA RB → Prop),
          (∀ ω, p ω → G.GoodView t m P ω) →
          (∀ ω, G.slackT c k t (q :: P.map Prod.fst) ω + d * ind (p ω)
            ≤ G.slackT c k t (P.map Prod.fst) ω) →
          c.lam k * D.mass (G.GoodView t m P) ≤ d * D.mass p →
          0 ≤ G.PotT D c t m (k + 1) P Z out := by
        intro d p hp hs hm
        have := D.wsum_mono (f := fun ω => ind (G.Cell t m P ω) *
            G.phiT c t k (q :: P.map Prod.fst) Z out ω
            + (d * ind (p ω) + (- c.lam k) * ind (G.GoodView t m P ω)))
          (g := fun ω => ind (G.Cell t m P ω) * G.phiT c t (k + 1) (P.map Prod.fst) Z out ω)
          (fun ω => by
            by_cases hcell : G.Cell t m P ω
            · have h2 := hs ω
              have h3 : ind (Z ω) ≤ ind (G.GoodView t m P ω) := ind_mono (fun hz => ⟨hcell, hZ ω hz hcell⟩)
              have h4 := Rat.mul_le_mul_of_nonneg_left h3 (c.lam0 k)
              have h5 := G.slack_step c k (t := t) (P.map Prod.fst) ω
              have h6 := c.hu k
              have h7 := c.hv k
              rw [ind_true hcell]; unfold phiT
              generalize (c.cA k - c.cA (k + 1)) * nB + (c.cB k - c.cB (k + 1)) * nA
                + (c.dA k - c.dA (k + 1)) * nA + (c.dB k - c.dB (k + 1)) * nB = Δ at h5 h6 h7
              by_cases hz : Z ω
              · rw [ind_true hz] at h4 ⊢; grind
              · rw [ind_false hz] at h4 ⊢; grind
            · rw [ind_false hcell, ind_false (fun h => hcell (hp ω h).1),
                ind_false (fun h : G.GoodView t m P ω => hcell h.1)]
              grind)
        rw [D.wsum_add, D.wsum_add, D.wsum_mass, D.wsum_mass] at this
        unfold PotT; grind
      have hg := D.mass_nonneg (G.GoodView t m P)
      have frA : ∀ ω, ((fr (G.qa G.T ω) (q :: P.map Prod.fst) : Nat) : Rat)
          ≤ (fr (G.qa G.T ω) (P.map Prod.fst) : Nat) := fun ω => by
        exact_mod_cast fr_cons_le _ _ _
      have frB : ∀ ω, ((fr (G.qb G.T ω) (q :: P.map Prod.fst) : Nat) : Rat)
          ≤ (fr (G.qb G.T ω) (P.map Prod.fst) : Nat) := fun ω => by
        exact_mod_cast fr_cons_le _ _ _
      rcases hq.2 with hh | hh
      · refine key (c.dA k) (fun ω => G.GoodView t m P ω ∧ q ∈ G.qa t ω) (fun ω h => h.1) (fun ω => ?_) ?_
        · have b := Rat.mul_le_mul_of_nonneg_left (frB ω) (c.dB0 k)
          by_cases hp : G.GoodView t m P ω ∧ q ∈ G.qa t ω
          · have hm := G.qa_mono ω hp.2 (G.T - t) (by omega)
            rw [hTe] at hm
            have : ((fr (G.qa G.T ω) (q :: P.map Prod.fst) : Nat) : Rat) + 1
                ≤ (fr (G.qa G.T ω) (P.map Prod.fst) : Nat) := by
              exact_mod_cast fr_cons_lt _ _ _ hm hq.1
            have a := Rat.mul_le_mul_of_nonneg_left this (c.dA0 k)
            rw [ind_true hp]; unfold slackT; grind
          · have a := Rat.mul_le_mul_of_nonneg_left (frA ω) (c.dA0 k)
            rw [ind_false hp]; unfold slackT; grind
        · have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hh) (c.dA0 k)
          have b := Rat.mul_le_mul_of_nonneg_right (c.hdA k) hg
          grind
      · refine key (c.dB k) (fun ω => G.GoodView t m P ω ∧ q ∈ G.qb t ω) (fun ω h => h.1) (fun ω => ?_) ?_
        · have b := Rat.mul_le_mul_of_nonneg_left (frA ω) (c.dA0 k)
          by_cases hp : G.GoodView t m P ω ∧ q ∈ G.qb t ω
          · have hm := G.qb_mono ω hp.2 (G.T - t) (by omega)
            rw [hTe] at hm
            have : ((fr (G.qb G.T ω) (q :: P.map Prod.fst) : Nat) : Rat) + 1
                ≤ (fr (G.qb G.T ω) (P.map Prod.fst) : Nat) := by
              exact_mod_cast fr_cons_lt _ _ _ hm hq.1
            have a := Rat.mul_le_mul_of_nonneg_left this (c.dB0 k)
            rw [ind_true hp]; unfold slackT; grind
          · have a := Rat.mul_le_mul_of_nonneg_left (frB ω) (c.dB0 k)
            rw [ind_false hp]; unfold slackT; grind
        · have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hh) (c.dB0 k)
          have b := Rat.mul_le_mul_of_nonneg_right (c.hdB k) hg
          grind
    · simp only [learnT, dite_eq_right h]
      exact hc _ P (G.light_of_not_heavyT D c h) hZ

theorem final_okT (m : Λ) (k : Nat) (P : List (Q × A)) (Z : Execution Q A RA RB → Prop)
    (hl : G.Light D (c.θA k) (c.θB k) G.T m P) (hZ : G.Tracked G.T m P Z) :
    0 ≤ G.PotT D c G.T m k P Z (fun _ => G.bestT D c k0 k m P) := by
  have : Nonempty K := ⟨k0⟩
  have hex : ∃ s, G.BestT D c k m P s := G.guess D (c.θA0 k) (c.θB0 k) (c.hA k) (c.hB k) m P hl
  have hb : G.BestT D c k m P (G.bestT D c k0 k m P) := by
    unfold bestT; rw [dite_eq_left hex]; exact choose_spec hex
  generalize G.bestT D c k0 k m P = s at hb
  have := D.wsum_mono
    (f := fun ω => 1 * ind (G.GoodView G.T m P ω ∧ G.sB ω = s)
      + (-(1 - 2 * c.ε k)) * ind (G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω))
    (g := fun ω => ind (G.Cell G.T m P ω) * G.phiT c G.T k (P.map Prod.fst) Z (fun _ => s) ω)
    (fun ω => by
      by_cases hcell : G.Cell G.T m P ω
      · have s1 := G.slack_nonnegT c k (Nat.le_refl _) (P.map Prod.fst) ω
        have s2 := c.hue k
        have s5 := c.v0 k
        have s3 : ind (G.GoodView G.T m P ω ∧ G.sB ω = s) ≤ ind (s = G.sB ω) :=
          ind_mono (fun h => h.2.symm)
        have e0 := c.ε0 k
        have e1 := c.ε1 k
        rw [ind_true hcell]; unfold phiT
        by_cases hz : Z ω ∧ G.sA ω = G.sB ω
        · rw [ind_true hz, ind_true hz.1, ind_true (p := G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω)
            ⟨⟨hcell, hZ ω hz.1 hcell⟩, hz.2⟩]
          grind
        · have s4 := Rat.mul_nonneg (Rat.le_of_lt e1) (ind_nonneg (G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω))
          rw [ind_false hz]
          by_cases hz' : Z ω
          · rw [ind_true hz']; grind
          · rw [ind_false hz']; grind
      · rw [ind_false hcell, ind_false (fun h : G.GoodView G.T m P ω ∧ G.sB ω = s => hcell h.1.1),
          ind_false (fun h : G.GoodView G.T m P ω ∧ G.sA ω = G.sB ω => hcell h.1.1)]
        grind)
  rw [D.wsum_add, D.wsum_mass, D.wsum_mass] at this
  unfold BestT at hb
  unfold PotT; grind

theorem advance_okT {t : Nat} (ht : t < G.T) (m : Λ) (k : Nat) (P : List (Q × A))
    (Z : Execution Q A RA RB → Prop) (out : Execution Q A RA RB → K)
    (hl : G.Light D (c.θA k) (c.θB k) t m P) (hZ : G.Tracked t m P Z)
    (ih : ∀ m', 0 ≤ G.PotT D c (t + 1) m' k P (fun ω => Z ω ∧ G.Good (t + 1) P ω) out) :
    0 ≤ G.PotT D c t m k P Z out := by
  have h1 : 0 ≤ D.wsum (fun ω => ind (G.Cell t m P ω) *
      G.phiT c (t + 1) k (P.map Prod.fst) (fun ω => Z ω ∧ G.Good (t + 1) P ω) out ω) := by
    refine D.wsum_cells (fun ω => G.pub (t + 1) (G.tr ω)) _ (fun l => ?_)
    by_cases hex : ∃ ω0, G.pub (t + 1) (G.tr ω0) = l ∧ G.Cell t m P ω0
    · obtain ⟨ω0, h0, hc0⟩ := hex
      refine Rat.le_trans (ih l) (D.wsum_mono (fun ω => rle_of_eq ?_))
      have : G.Cell (t + 1) l P ω ↔ (G.pub (t + 1) (G.tr ω) = l ∧ G.Cell t m P ω) :=
        ⟨fun h => ⟨h.1, (G.pub_refine t _ _ (h.1.trans h0.symm)).trans hc0.1, h.2⟩,
         fun h => ⟨h.1, h.2.2⟩⟩
      rw [ind_congr this, ← Rat.mul_assoc]; congr 1; unfold ind; grind
    · refine D.wsum_nonneg (fun ω => ?_)
      by_cases e : G.pub (t + 1) (G.tr ω) = l
      · rw [ind_false (p := G.Cell t m P ω) (fun h => hex ⟨ω, e, h⟩)]; grind
      · rw [ind_false e]; grind
  have sc : ∀ {x y θ cc : Rat}, 0 ≤ y → (1 - 2 * c.ε k) * x ≤ θ * y →
      θ * c.J k ≤ cc * (1 - 2 * c.ε k) → c.J k * x ≤ cc * y := fun {x y θ cc} hy h hc =>
    le_of_scaled (θ := θ * c.J k) (c.ε1 k) hy
      (by have := Rat.mul_le_mul_of_nonneg_left h (c.J0 k); grind) hc
  have fB := sc (D.mass_nonneg _)
    (G.fail_B D (c.θA0 k) (c.θB0 k) (c.hA k) (c.hB k) ht m P hl) (c.hcA k)
  have fA := sc (D.mass_nonneg _)
    (G.fail_A D (c.θA0 k) (c.θB0 k) (c.hA k) (c.hB k) ht m P hl) (c.hcB k)
  have := D.wsum_mono
    (f := fun ω => ind (G.Cell t m P ω) *
      G.phiT c (t + 1) k (P.map Prod.fst) (fun ω => Z ω ∧ G.Good (t + 1) P ω) out ω
      + ((c.cA k * ind (G.GoodView t m P ω ∧ G.nb t ω ≠ none)
        + (-(c.J k)) * ind (G.GoodView t m P ω ∧ ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst))
      + (c.cB k * ind (G.GoodView t m P ω ∧ G.na t ω ≠ none)
        + (-(c.J k)) * ind (G.GoodView t m P ω ∧ ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst))))
    (g := fun ω => ind (G.Cell t m P ω) * G.phiT c t k (P.map Prod.fst) Z out ω)
    (fun ω => by
      by_cases hcell : G.Cell t m P ω
      · have lb : (((G.qb t ω).length : Nat) : Rat) + ind (G.GoodView t m P ω ∧ G.nb t ω ≠ none)
            ≤ ((G.qb (t + 1) ω).length : Nat) := by
          rw [G.qb_succ t ω ht]
          cases hn : G.nb t ω with
          | none => rw [ind_false (by simp)]; simp; grind
          | some q =>
            have := ind_le_one (G.GoodView t m P ω ∧ some q ≠ none)
            simp [Rat.natCast_add] at this ⊢; grind
        have la : (((G.qa t ω).length : Nat) : Rat) + ind (G.GoodView t m P ω ∧ G.na t ω ≠ none)
            ≤ ((G.qa (t + 1) ω).length : Nat) := by
          rw [G.qa_succ t ω ht]
          cases hn : G.na t ω with
          | none => rw [ind_false (by simp)]; simp; grind
          | some q =>
            have := ind_le_one (G.GoodView t m P ω ∧ some q ≠ none)
            simp [Rat.natCast_add] at this ⊢; grind
        have a1 := Rat.mul_le_mul_of_nonneg_left lb (c.cA0 k)
        have a2 := Rat.mul_le_mul_of_nonneg_left la (c.cB0 k)
        have a4 : ind (Z ω) ≤ ind (Z ω ∧ G.Good (t + 1) P ω)
            + (ind (G.GoodView t m P ω ∧ ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst)
            + ind (G.GoodView t m P ω ∧ ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst)) := by
          refine Rat.le_trans (ind_mono ?_) (Rat.le_trans (ind_or _ _)
            (Rat.add_le_add_left.2 (ind_or _ _)))
          intro hz
          have hgood := hZ ω hz hcell
          by_cases hg : G.Good (t + 1) P ω
          · exact Or.inl ⟨hz, hg⟩
          · right
            unfold Good at hg
            rw [G.qa_succ t ω ht, G.qb_succ t ω ht] at hg
            obtain ⟨q, hq⟩ := Classical.not_forall.1 hg
            have hq1 : q ∈ G.qa t ω ++ (G.na t ω).toList := by grind
            have hq2 : q ∈ G.qb t ω ++ (G.nb t ω).toList := by grind
            have hq3 : q ∉ P.map Prod.fst := by grind
            rcases G.one_asks t ω ht with e | e
            · rw [e] at hq1
              have h1 : q ∈ G.qa t ω := by simpa using hq1
              rcases List.mem_append.1 hq2 with h2 | h2
              · exact absurd (hgood q h1 h2) hq3
              · exact Or.inl ⟨⟨hcell, hgood⟩, q, by simpa using h2, h1, hq3⟩
            · rw [e] at hq2
              have h2 : q ∈ G.qb t ω := by simpa using hq2
              rcases List.mem_append.1 hq1 with h1 | h1
              · exact absurd (hgood q h1 h2) hq3
              · exact Or.inr ⟨⟨hcell, hgood⟩, q, by simpa using h1, h2, hq3⟩
        have n1 := ind_nonneg (G.GoodView t m P ω ∧ ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst)
        have n2 := ind_nonneg (G.GoodView t m P ω ∧ ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst)
        rw [ind_true hcell]; unfold phiT slackT
        generalize ind (G.GoodView t m P ω ∧ ∃ q, G.nb t ω = some q ∧ q ∈ G.qa t ω ∧ q ∉ P.map Prod.fst) = x1 at *
        generalize ind (G.GoodView t m P ω ∧ ∃ q, G.na t ω = some q ∧ q ∈ G.qb t ω ∧ q ∉ P.map Prod.fst) = x2 at *
        have j0 := Rat.mul_nonneg (c.J0 k) (show 0 ≤ x1 + x2 by grind)
        by_cases hz : Z ω
        · by_cases hg : G.Good (t + 1) P ω
          · rw [ind_true hz, ind_true (p := Z ω ∧ G.Good (t + 1) P ω) ⟨hz, hg⟩,
              ind_congr (p := (Z ω ∧ G.Good (t + 1) P ω) ∧ G.sA ω = G.sB ω) (q := Z ω ∧ G.sA ω = G.sB ω)
                (by simp [hg])]
            grind
          · rw [ind_true hz, ind_false (p := Z ω ∧ G.Good (t + 1) P ω) (fun h => hg h.2)] at a4
            rw [ind_true hz, ind_false (p := Z ω ∧ G.Good (t + 1) P ω) (fun h => hg h.2),
              ind_false (p := (Z ω ∧ G.Good (t + 1) P ω) ∧ G.sA ω = G.sB ω) (fun h => hg h.1.2)]
            have j1 := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ x1 + x2 by grind) (c.J0 k)
            have j2 := c.hJ k
            have j3 := ind_le_one (Z ω ∧ G.sA ω = G.sB ω)
            grind
        · rw [ind_false hz, ind_false (p := Z ω ∧ G.Good (t + 1) P ω) (fun h => hz h.1),
            ind_false (p := (Z ω ∧ G.Good (t + 1) P ω) ∧ G.sA ω = G.sB ω) (fun h => hz h.1.1),
            ind_false (p := Z ω ∧ G.sA ω = G.sB ω) (fun h => hz h.1)]
          grind
      · rw [ind_false hcell, ind_false (fun h : _ ∧ G.nb t ω ≠ none => hcell h.1.1),
          ind_false (fun h : _ ∧ G.na t ω ≠ none => hcell h.1.1),
          ind_false (fun h : G.GoodView t m P ω ∧ ∃ q, G.nb t ω = some q ∧ _ => hcell h.1.1),
          ind_false (fun h : G.GoodView t m P ω ∧ ∃ q, G.na t ω = some q ∧ _ => hcell h.1.1)]
        grind)
  rw [D.wsum_add, D.wsum_add, D.wsum_add, D.wsum_add, D.wsum_mass, D.wsum_mass, D.wsum_mass,
    D.wsum_mass] at this
  unfold PotT; grind

theorem eve_okT : ∀ r, r ≤ G.T → ∀ m k P Z, G.Tracked (G.T - r) m P Z →
    0 ≤ G.PotT D c (G.T - r) m k P Z (fun ω => (G.eveT D c k0 (G.tr ω) r k P).run ω.2.2) := by
  intro r
  induction r with
  | zero =>
    intro _ m k P Z hZ
    simp only [Nat.sub_zero] at *
    have := G.learn_okT D c k0 (Nat.le_refl _) m (fun _ j P => .ret (G.bestT D c k0 j m P)) Z
      (fun k P hl hZ => G.final_okT D c k0 m k P Z hl hZ) k P hZ
    rwa [G.Pot_congrT D c (o' := fun ω => (G.eveT D c k0 (G.tr ω) 0 k P).run ω.2.2)
      (fun ω h => by simp only [eveT, h.1])] at this
  | succ r ih =>
    intro hr m k P Z hZ
    have := G.learn_okT D c k0 (t := G.T - (r + 1)) (by omega) m (fun x => G.eveT D c k0 x r) Z
      (fun k P hl hZ => G.advance_okT D c (by omega) m k P Z _ hl hZ (fun m' => by
        have e : G.T - (r + 1) + 1 = G.T - r := by omega
        rw [e]
        exact ih (by omega) m' k P _ (fun ω h _ => h.2))) k P hZ
    rwa [G.Pot_congrT D c (o' := fun ω => (G.eveT D c k0 (G.tr ω) (r + 1) k P).run ω.2.2)
      (fun ω h => by simp only [eveT, h.1])] at this

theorem attackT (x0 : Λ) (N : Nat) :
    D.mass (fun ω => G.sA ω = G.sB ω)
      - (c.u N + c.cA N * nB + c.cB N * nA + c.dA N * nA + c.dB N * nB) * D.mass (fun _ => True)
      ≤ D.mass (fun ω => (G.eveT D c k0 (G.tr ω) G.T N []).run ω.2.2 = G.sB ω) := by
  have h := G.eve_okT D c k0 G.T (Nat.le_refl _) (G.pub 0 x0) N [] (fun _ => True)
    (by intro ω _ _ q hq; rw [Nat.sub_self, G.qa_zero] at hq; simp at hq)
  rw [Nat.sub_self] at h
  have := D.wsum_mono
    (f := fun ω => ind (G.Cell 0 (G.pub 0 x0) [] ω) * G.phiT c 0 N (([] : List (Q × A)).map Prod.fst)
      (fun _ => True) (fun ω => (G.eveT D c k0 (G.tr ω) G.T N []).run ω.2.2) ω)
    (g := fun ω => 1 * ind ((G.eveT D c k0 (G.tr ω) G.T N []).run ω.2.2 = G.sB ω)
      + ((-1) * ind (G.sA ω = G.sB ω)
      + (c.u N + c.cA N * nB + c.cB N * nA + c.dA N * nA + c.dB N * nB) * ind True))
    (fun ω => by
      have hcell : G.Cell 0 (G.pub 0 x0) [] ω := ⟨G.pub_zero _ _, by simp⟩
      have f1 : ((fr (G.qa G.T ω) (([] : List (Q × A)).map Prod.fst) : Nat) : Rat) ≤ nA := by
        exact_mod_cast Nat.le_trans (fr_le _ _) (G.qa_len _ ω (Nat.le_refl _))
      have f2 : ((fr (G.qb G.T ω) (([] : List (Q × A)).map Prod.fst) : Nat) : Rat) ≤ nB := by
        exact_mod_cast Nat.le_trans (fr_le _ _) (G.qb_len _ ω (Nat.le_refl _))
      have a1 := Rat.mul_le_mul_of_nonneg_left f1 (c.dA0 N)
      have a2 := Rat.mul_le_mul_of_nonneg_left f2 (c.dB0 N)
      rw [ind_true hcell, ind_true trivial]
      unfold phiT slackT
      rw [G.qa_zero, G.qb_zero, ind_congr (p := True ∧ G.sA ω = G.sB ω) (q := G.sA ω = G.sB ω) (by simp)]
      simp only [List.length_nil, Rat.natCast_ofNat]
      rw [ind_true trivial]
      grind)
  rw [D.wsum_add, D.wsum_add, D.wsum_mass, D.wsum_mass,
    D.wsum_mass _ (fun _ => True)] at this
  unfold PotT at h; grind

end Game
end QueryModel
