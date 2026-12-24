import GameTree
import StratifiedProduct
import InterleavedAgreement
import JohnsonCounting
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- One committed level: t strata of s points, g grinding bits, generator matrix gen,
agreement A, degree bound D, MCA count N, list bound L. Messages vanish outside the positions sup. -/
structure Code (F P : Type) where
  (t s g A D N L : ℕ)
  gen : Fin t × Fin s → P → F
  sup : P → Prop

variable {F : Type} [Field F] [Fintype F] {P : Type} [Fintype P]

abbrev Code.I (c : Code F P) := Fin c.t × Fin c.s

def Code.enc (c : Code F P) : (P → F) →ₗ[F] (c.I → F) where
  toFun f x := ∑ p, f p * c.gen x p
  map_add' f g := by ext x; simp [add_mul, sum_add_distrib]
  map_smul' a f := by ext x; simp [mul_sum, mul_assoc]

/-- The messages of the level. -/
def Code.msgs (c : Code F P) : Submodule F (P → F) where
  carrier := {f | ∀ p, ¬ c.sup p → f p = 0}
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' a f hf p hp := by simp [hf p hp]

structure Code.Good (c : Code F P) : Prop where
  dist : ∀ f ∈ c.msgs, f ≠ 0 → ∀ S : Finset c.I, (∀ x ∈ S, c.enc f x = 0) → #S ≤ c.D
  hA : c.D < c.A
  hA2 : 2 ≤ c.A
  ht : 0 < c.t
  hs : 0 < c.s
  /-- Mutual correlated agreement with exceptional count N (hypothesis). -/
  mca : ∀ f g, #{γ | Bad (c.msgs.map c.enc) c.A f g γ} ≤ c.N
  /-- L is at least floor(n(A-D)/(A^2-nD)). -/
  hL : ∀ m : ℕ, (m : ℤ) * (c.A ^ 2 - (c.t * c.s : ℕ) * c.D) ≤ (c.t * c.s : ℕ) * (c.A - c.D) → m ≤ c.L

/-- W is in the list Lam(u). -/
def Code.In (c : Code F P) {R : Type} (u : R → c.I → F) (W : R → P → F) : Prop :=
  ∃ S : Finset c.I, c.A ≤ #S ∧ ∀ r, W r ∈ c.msgs ∧ ∀ x ∈ S, c.enc (W r) x = u r x

noncomputable def Code.Bscaled (c : Code F P) : ℝ := c.N * Fintype.card F / (Fintype.card F - 1)

variable {c : Code F P}

theorem Code.Good.eq (h : c.Good) {f g : P → F} (hf : f ∈ c.msgs) (hg : g ∈ c.msgs) {S : Finset c.I} (hS : c.D < #S)
    (e : ∀ x ∈ S, c.enc f x = c.enc g x) : f = g := by
  by_contra hne
  have := h.dist (f - g) (sub_mem hf hg) (sub_ne_zero.mpr hne) S fun x hx => by
    rw [map_sub, Pi.sub_apply, e x hx, sub_self]
  omega

theorem Code.Good.list (h : c.Good) {R : Type} (u : R → c.I → F) (Λ : Finset (R → P → F))
    (hΛ : ∀ W ∈ Λ, c.In u W) : #Λ ≤ c.L := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty Λ := hne.to_subtype
  choose S hS1 hS2 using fun W : Λ => hΛ W.1 W.2
  apply h.hL
  have := johnson S c.A c.D hS1 (fun l l' hl => by
    by_contra hlt
    apply hl
    ext1; funext r
    apply h.eq (hS2 l r).1 (hS2 l' r).1 (not_le.mp hlt)
    intro x hx
    rw [(hS2 l r).2 x (mem_inter.mp hx).1, (hS2 l' r).2 x (mem_inter.mp hx).2])
  simpa using this

/-- One fold along a line: outside Bscaled + d L challenges no list element of the folded word is live. -/
theorem line_step (h : c.Good) {σ : Type} [Fintype σ] (u v : σ → c.I → F) (d : ℕ)
    (Live : F → (σ → P → F) → Prop)
    (hl : ∀ W0 W1, c.In (Sum.elim u v) (Sum.elim W0 W1) →
      ∀ Z : Finset F, (∀ x ∈ Z, Live x (fun r => W0 r + x • W1 r)) → #Z ≤ d) :
    ∃ B : Finset F, (#B : ℝ) ≤ c.Bscaled + d * c.L ∧
      ∀ x, x ∉ B → ∀ W, c.In (fun r => u r + x • v r) W → ¬ Live x W := by
  let Λ : Finset (σ ⊕ σ → P → F) := univ.filter (c.In (Sum.elim u v))
  have hΛ : #Λ ≤ c.L := h.list _ Λ fun W hW => (mem_filter.mp hW).2
  have h1 := mca_interleave _ c.A c.N h.mca u v
  have h2 := union_le Λ (fun W x => Live x (fun r => W (.inl r) + x • W (.inr r))) d (fun W hW =>
    hl (fun r => W (.inl r)) (fun r => W (.inr r))
      (by convert (mem_filter.mp hW).2 using 1; funext r; cases r <;> rfl) _ (by simp))
  refine ⟨(univ.filter fun γ => BadI (c.msgs.map c.enc) c.A u v γ) ∪
    (univ.filter fun x => ∃ W ∈ Λ, Live x (fun r => W (.inl r) + x • W (.inr r))), ?_, ?_⟩
  · have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hq' : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
      have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq
      linarith
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    push_cast
    apply add_le_add
    · rw [Code.Bscaled, le_div_iff₀ hq']
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast [Nat.cast_sub hq.le] at this
      exact this
    · have := le_trans h2 (Nat.mul_le_mul_right d hΛ)
      rw [mul_comm] at this
      exact_mod_cast this
  · intro x hx W ⟨S, hS, hW⟩ hlive
    rw [mem_union, not_or] at hx
    have hb : ∀ r, u r ∈ agree (c.msgs.map c.enc) S ∧ v r ∈ agree (c.msgs.map c.enc) S := by
      by_contra hn
      exact hx.1 (mem_filter.mpr ⟨mem_univ _, S, hS, fun r => ⟨_, ⟨W r, (hW r).1, rfl⟩, (hW r).2⟩, hn⟩)
    have h0 : ∀ r, ∃ f ∈ c.msgs, ∀ i ∈ S, c.enc f i = u r i := fun r => by
      obtain ⟨_, ⟨f, hf, rfl⟩, e⟩ := (hb r).1; exact ⟨f, hf, e⟩
    have h1 : ∀ r, ∃ f ∈ c.msgs, ∀ i ∈ S, c.enc f i = v r i := fun r => by
      obtain ⟨_, ⟨f, hf, rfl⟩, e⟩ := (hb r).2; exact ⟨f, hf, e⟩
    choose W0 m0 e0 using h0
    choose W1 m1 e1 using h1
    apply hx.2
    refine mem_filter.mpr ⟨mem_univ _, Sum.elim W0 W1, mem_filter.mpr ⟨mem_univ _, S, hS, ?_⟩, ?_⟩
    · rintro (r | r)
      · exact ⟨m0 r, e0 r⟩
      · exact ⟨m1 r, e1 r⟩
    · convert hlive using 1
      funext r
      apply h.eq (add_mem (m0 r) (c.msgs.smul_mem x (m1 r))) (hW r).1 (lt_of_lt_of_le h.hA hS)
      intro i hi
      simp [(hW r).2 i hi, e0 r i hi, e1 r i hi]

variable [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]

/-- k fold rounds on a committed level, error (Bscaled + 2L)/q each. -/
noncomputable def folds (c : Code F P) (msg : ℕ → F → V) : ∀ k, V → (Pt F k → V → Game) → Game
  | 0, v, K => K () v
  | k + 1, v, K => rnd (F × F) (c.Bscaled + (2 : ℕ) * c.L) fun m x =>
      folds c msg k (msg (2 * k) m.1 + x • (v + msg (2 * k + 1) m.2) + x ^ 2 • msg (2 * k + 1) m.2)
        fun r v' => K (x, r) v'

theorem folds_doomed (h : c.Good) {Γ : Type} [Fintype Γ] (g : Γ → c.I → F)
    (ev : (Γ → P → F) → V →ₗ[F] F) (msg : ℕ → F → V) :
    ∀ k (u : Cube k → c.I → F) (A : Cube k → P → F) (v : V) (K : Pt F k → V → Game),
    (∀ W G, c.In (Sum.elim u g) (Sum.elim W G) → ∑ r, ∑ p, W r p * A r p ≠ ev G v) →
    (∀ r v', (∀ f G, c.In (Sum.elim (fun _ : Unit => fun x => mle r (u · x)) g) (Sum.elim (fun _ => f) G) →
      ∑ p, f p * mle r (A · p) ≠ ev G v') → Doomed (K r v')) →
    Doomed (folds c msg k v K)
  | 0, u, A, v, K, hv, hK => hK () v fun f G hf => by
      have := hv (fun _ => f) G (by simp only [mle0] at hf; exact hf)
      rw [sum_cube0] at this
      simpa only [mle0] using this
  | k + 1, u, A, v, K, hv, hK => by
      apply rnd_doomed
      intro m
      obtain ⟨B, hB, hk⟩ := line_step h (σ := Cube k ⊕ Γ) (Sum.elim (fun r => u (false, r)) g)
        (Sum.elim (fun r => u (false, r) + u (true, r)) 0) 2
        (fun x W => ∑ r, ∑ p, W (.inl r) p * fold x (A · p) r = ev (fun γ => W (.inr γ))
          (msg (2 * k) m.1 + x • (v + msg (2 * k + 1) m.2) + x ^ 2 • msg (2 * k + 1) m.2))
        (by
          rintro W0 W1 ⟨S, hS, hW⟩ Z hZ
          have z1 : ∀ γ, W1 (.inr γ) = 0 := fun γ =>
            h.eq (hW (.inr (.inr γ))).1 (zero_mem _) (lt_of_lt_of_le h.hA hS) fun i hi => by
              simpa using (hW (.inr (.inr γ))).2 i hi
          have := hv (fun r => if r.1 then W0 (.inl r.2) + W1 (.inl r.2) else W0 (.inl r.2))
            (fun γ => W0 (.inr γ)) ⟨S, hS, by
              rintro (⟨b, r⟩ | γ)
              · have m0 : W0 (.inl r) ∈ c.msgs := (hW (.inl (.inl r))).1
                have m1 : W1 (.inl r) ∈ c.msgs := (hW (.inr (.inl r))).1
                refine ⟨by cases b; exacts [m0, add_mem m0 m1], fun i hi => ?_⟩
                have a0 : c.enc (W0 (.inl r)) i = u (false, r) i := (hW (.inl (.inl r))).2 i hi
                have a1 : c.enc (W1 (.inl r)) i = u (false, r) i + u (true, r) i := (hW (.inr (.inl r))).2 i hi
                cases b
                · exact a0
                · show c.enc (W0 (.inl r) + W1 (.inl r)) i = u (true, r) i
                  rw [map_add, Pi.add_apply, a0, a1]
                  linear_combination (u (false, r) i) * (two0 (F := F))
              · exact hW (.inl (.inr γ))⟩
          rw [sum_cubeS] at this
          refine plain_step (I := Cube k × P) (fun i => W0 (.inl i.1) i.2)
            (fun i => W0 (.inl i.1) i.2 + W1 (.inl i.1) i.2) (fun i => A (false, i.1) i.2)
            (fun i => A (true, i.1) i.2) _ (ev (fun γ => W0 (.inr γ)) (msg (2 * k) m.1))
            (ev (fun γ => W0 (.inr γ)) (msg (2 * k + 1) m.2))
            (by rw [Fintype.sum_prod_type]; simpa [sum_add_distrib] using this) Z ?_
          intro x hx
          have e := hZ x hx
          simp only [z1, smul_zero, add_zero, map_add, map_smul, smul_eq_mul] at e
          rw [← e, Fintype.sum_prod_type]
          refine sum_congr rfl fun r _ => sum_congr rfl fun p _ => ?_
          simp only [fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          linear_combination (x * W0 (.inl r) p) * (two0 (F := F)))
      refine ⟨B, hB, fun x hx => ?_⟩
      apply folds_doomed h g ev msg k (fun r i => fold x (u · i) r) (fun r p => fold x (A · p) r)
      · intro W G hW
        refine hk x hx (Sum.elim W G) ?_
        convert hW using 1
        funext r i
        cases r <;> simp [fold, mul_add]
      · intro r v' h'
        apply hK
        simpa only [mleS] using h'

/-- Query round on level c; Lnext bounds the list size of the next level.
Challenge: g check bits, one index per stratum, gam. -/
noncomputable def query (c : Code F P) (Lnext : ℕ) (M : Type)
    (K : M → (Fin c.t → Fin c.s) → F → Game) : Game :=
  .round (M × ℕ) (Fin (2 ^ c.g) × (Fin c.t → Fin c.s) × F) inferInstance
    (1 / 2 ^ c.g * ((((c.A : ℝ) - 1) / (c.t * c.s)) ^ c.t + (c.t + 1) * Lnext / Fintype.card F))
    fun m ch => if (ch.1 : ℕ) = 0 then K m.1 ch.2.1 ch.2.2 else .done False

/-- Updated weight and claim: A + gam*w + sum gam^(j+2) gen(x_j). -/
def updA (c : Code F P) (A w : P → F) (x : Fin c.t → Fin c.s) (gam : F) : P → F :=
  fun p => A p + gam * w p + ∑ j : Fin c.t, gam ^ ((j : ℕ) + 2) * c.gen (j, x j) p
def updC (c : Code F P) (uf : c.I → F) (v y : F) (x : Fin c.t → Fin c.s) (gam : F) : F :=
  v + gam * y + ∑ j : Fin c.t, gam ^ ((j : ℕ) + 2) * uf (j, x j)

theorem query_doomed (h : c.Good) (Lnext : ℕ) {M : Type} (K : M → (Fin c.t → Fin c.s) → F → Game)
    (uf : c.I → F) (A w : P → F) (v : F) (y : M → F) (Λ : M → Finset (P → F)) (hΛ : ∀ m, #(Λ m) ≤ Lnext)
    (hm : ∀ m, ∀ f ∈ Λ m, f ∈ c.msgs)
    (hv : ∀ f, c.In (fun _ : Unit => uf) (fun _ => f) → ∑ p, f p * A p ≠ v)
    (huniq : ∀ m, ∀ f ∈ Λ m, ∀ f' ∈ Λ m, ∑ p, f p * w p = ∑ p, f' p * w p → f = f')
    (hK : ∀ m x gam, (∀ f ∈ Λ m, ∑ p, f p * updA c A w x gam p ≠ updC c uf v (y m) x gam) →
      Doomed (K m x gam)) : Doomed (query c Lnext M K) := by
  apply round_doomed
  rintro ⟨m, nonce⟩
  have : Nonempty (Fin c.s) := ⟨⟨0, h.hs⟩⟩
  let X1 : Finset (Fin c.t → Fin c.s) := univ.filter fun x => ∃ f ∈ Λ m, ∑ p, f p * A p = v ∧
    ∑ p, f p * w p = y m ∧ ∀ j, c.enc f (j, x j) = uf (j, x j)
  let G : (Fin c.t → Fin c.s) → Finset F := fun x => univ.filter fun gam => ∃ f ∈ Λ m, x ∉ X1 ∧
    ∑ p, f p * updA c A w x gam p = updC c uf v (y m) x gam
  have hts : (0 : ℝ) < c.t * c.s := by have := h.ht; have := h.hs; positivity
  have ha : (0 : ℝ) < ((c.A : ℝ) - 1) / (c.t * c.s) := by
    have : (2 : ℝ) ≤ c.A := by exact_mod_cast h.hA2
    exact div_pos (by linarith) hts
  have hX : (#X1 : ℝ) ≤ (((c.A : ℝ) - 1) / (c.t * c.s)) ^ c.t * Fintype.card (Fin c.t → Fin c.s) := by
    rcases X1.eq_empty_or_nonempty with e | ⟨x0, hx0⟩
    · rw [e]; simp only [card_empty, Nat.cast_zero]; positivity
    obtain ⟨f, hf, e1, e2, -⟩ := (mem_filter.mp hx0).2
    have hlt : #(univ.filter fun i => c.enc f i = uf i) < c.A := by
      by_contra hn
      exact hv f ⟨_, not_lt.mp hn, fun _ => ⟨hm m f hf, fun x hx => (mem_filter.mp hx).2⟩⟩ e1
    have := stratified_count (univ.filter fun i => c.enc f i = uf i) _ ha (by
      simp only [Fintype.card_fin]
      rw [div_mul_cancel₀ _ hts.ne', le_sub_iff_add_le]
      exact_mod_cast hlt)
    rw [Fintype.card_fin] at this
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) this
    intro x hx
    obtain ⟨f', hf', -, e2', e3⟩ := (mem_filter.mp hx).2
    obtain rfl := huniq m f hf f' hf' (e2.trans e2'.symm)
    simpa using e3
  have hG : ∀ x, #(G x) ≤ Lnext * (c.t + 1) := fun x => by
    refine le_trans (le_of_eq ?_) (le_trans (union_le (Λ m) (fun f gam => x ∉ X1 ∧
      ∑ p, f p * updA c A w x gam p = updC c uf v (y m) x gam) (c.t + 1) ?_)
      (Nat.mul_le_mul_right _ (hΛ m)))
    · congr 1; ext; simp [G]
    intro f hf
    by_cases hx : x ∈ X1
    · simp [hx]
    let co : Fin (c.t + 2) → F := Fin.cons (∑ p, f p * A p - v) (Fin.cons (∑ p, f p * w p - y m)
      fun j => c.enc f (j, x j) - uf (j, x j))
    have : ∃ j, co j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (mem_filter.mpr ⟨mem_univ _, f, hf, sub_eq_zero.mp (hn 0), sub_eq_zero.mp (hn 1),
        fun j => sub_eq_zero.mp (hn j.succ.succ)⟩)
    obtain ⟨j0, hj0⟩ := this
    apply pow_roots (fun j : Fin (c.t + 2) => (j : ℕ)) Fin.val_injective _
      (fun j => Nat.lt_succ_iff.mp j.2) co j0 hj0
    intro gam hg
    simp only [mem_filter] at hg
    have e := hg.2.2
    simp only [updA, updC, mul_add, sum_add_distrib, mul_sum] at e
    rw [sum_comm] at e
    simp only [Fin.sum_univ_succ, co, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, zero_add, pow_one, mul_sub, sum_sub_distrib]
    have e2 : ∑ j : Fin c.t, gam ^ ((j : ℕ) + 1 + 1) * c.enc f (j, x j)
        = ∑ j : Fin c.t, ∑ p, f p * (gam ^ ((j : ℕ) + 2) * c.gen (j, x j) p) :=
      sum_congr rfl fun j _ => by
        show _ * ∑ p, f p * c.gen (j, x j) p = _
        rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    have e3 : gam * ∑ p, f p * w p = ∑ p, f p * (gam * w p) := by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    rw [e2, e3]
    linear_combination e
  let B2 : Finset ((Fin c.t → Fin c.s) × F) := (X1 ×ˢ univ) ∪ univ.biUnion fun x => {x} ×ˢ G x
  have hB2 : #B2 ≤ #X1 * Fintype.card F + Fintype.card (Fin c.t → Fin c.s) * (Lnext * (c.t + 1)) := by
    refine le_trans (card_union_le _ _) (add_le_add (by simp) ?_)
    exact card_biUnion_le_card_mul _ _ _ fun x _ => by simpa using hG x
  refine ⟨{(⟨0, by positivity⟩ : Fin (2 ^ c.g))} ×ˢ B2, ?_, ?_⟩
  · have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have := (Nat.cast_le (α := ℝ)).mpr hB2
    rw [card_product, card_singleton, one_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast at this ⊢
    refine le_trans this (le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hX hq.le) _) (le_of_eq ?_))
    generalize (((c.A : ℝ) - 1) / (c.t * c.s)) ^ c.t = a
    field_simp
  · rintro ⟨b, x, gam⟩ hc
    dsimp only
    split_ifs with hb
    · apply hK
      intro f hf e
      apply hc
      refine mem_product.mpr ⟨mem_singleton.mpr (Fin.ext hb), ?_⟩
      by_cases hx : x ∈ X1
      · exact mem_union_left _ (mem_product.mpr ⟨hx, mem_univ _⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, mem_product.mpr
          ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, f, hf, hx, e⟩⟩⟩)
    · exact fun h => h

#print axioms folds_doomed
#print axioms query_doomed
end LeafProofGame
