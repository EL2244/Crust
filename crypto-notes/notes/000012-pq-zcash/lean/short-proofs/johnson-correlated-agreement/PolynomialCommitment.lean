import CommittedLevel
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Index of the vector that still has fold schedule ks and final length 2^m. -/
@[reducible] def Idx (m : ℕ) : List ℕ → Type
  | [] => Cube m
  | k :: ks => Cube k × Idx m ks

instance idxFin (m : ℕ) : ∀ ks, Fintype (Idx m ks)
  | [] => cubeFin m
  | k :: ks => @instFintypeProd _ _ (cubeFin k) (idxFin m ks)

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- Codes and out-of-domain weights ten(zeta) for every remaining schedule. -/
structure Sched (F : Type) (m : ℕ) where
  code : ∀ ks, Code F (Idx m ks)
  ood : ∀ ks, F → Idx m ks → F
  dO : List ℕ → ℕ
  /-- A message interleaves messages of the next level. -/
  sup : ∀ k ks c p, (code (k :: ks)).sup (c, p) ↔ (code ks).sup p

def Sched.Good {m} (s : Sched F m) : List ℕ → Prop
  | [] => (s.code []).Good
  | k :: ks => (s.code (k :: ks)).Good ∧
      (∀ f ∈ (s.code (k :: ks)).msgs, f ≠ 0 → ∀ Z : Finset F,
        (∀ z ∈ Z, ∑ p, f p * s.ood (k :: ks) z p = 0) → #Z ≤ s.dO (k :: ks)) ∧ s.Good ks

theorem Sched.Good.head {m} {s : Sched F m} : ∀ {ks}, s.Good ks → (s.code ks).Good
  | [], h => h
  | _ :: _, h => h.1

/-- The later levels and the final rounds. uf is the folded word of the previous level, (A, v) the running claim. -/
noncomputable def tail {m} (s : Sched F m) :
    ∀ ks, ((s.code ks).I → F) → (Idx m ks → F) → F → Game
  | [], uf, A, v => query (s.code []) 1 (s.code []).msgs fun f x gam =>
      plain 1 (fun _ h => h) m (updC (s.code []) uf v 0 x gam) fun r v' =>
        .done (mle r f.1 * mle r (updA (s.code []) A 0 x gam) = v')
  | k :: ks, uf, A, v =>
      rnd (Cube k → (s.code ks).I → F) ((s.dO (k :: ks) : ℝ) * (((s.code ks).L.choose 2 : ℕ) : ℝ)) fun u ζ =>
        query (s.code (k :: ks)) (s.code ks).L F fun y x gam =>
          folds (s.code ks) (fun _ h => h) k (updC (s.code (k :: ks)) uf v y x gam) fun r v' =>
            tail s ks (fun i => mle r (u · i))
              (fun p => mle r fun c => updA (s.code (k :: ks)) A (s.ood (k :: ks) ζ) x gam (c, p)) v'

theorem tail_doomed {m} (s : Sched F m) : ∀ ks (_ : s.Good ks) uf A v,
    (∀ f, (s.code ks).In (fun _ : Unit => uf) (fun _ => f) → ∑ p, f p * A p ≠ v) →
    Doomed (tail s ks uf A v)
  | [], h, uf, A, v, hv => by
      apply query_doomed h 1 _ uf A 0 v (fun _ => 0) (fun f => {f.1}) (by simp)
        (fun f _ ha => mem_singleton.mp ha ▸ f.2) hv
      · intro f a ha b hb _
        rw [mem_singleton.mp ha, mem_singleton.mp hb]
      · intro f x gam hf
        apply plain_doomed {f.1} 1 (by simp) (fun _ => LinearMap.id) _ m (fun f => f)
          (updA (s.code []) A 0 x gam) _ _ hf
        intro r v' h'
        exact h' f.1 (mem_singleton_self _)
  | k :: ks, h, uf, A, v, hv => by
      apply rnd_doomed
      intro u
      let Λ : Finset (Cube k × Idx m ks → F) := univ.filter fun f => (s.code ks).In u (Function.curry f)
      have hΛ : #Λ ≤ (s.code ks).L := by
        rw [← card_image_of_injective Λ Function.curry_injective]
        apply h.2.2.head.list u
        intro W hW
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hW
        exact (mem_filter.mp hf).2
      have hm : ∀ f ∈ Λ, f ∈ (s.code (k :: ks)).msgs := fun f hf p hp => by
        obtain ⟨_, -, hW⟩ := (mem_filter.mp hf).2
        exact (hW p.1).1 p.2 fun e => hp ((s.sup k ks p.1 p.2).2 e)
      let Live : Finset (Cube k × Idx m ks → F) → F → Prop := fun T ζ => ∃ f f', f ≠ f' ∧ T = {f, f'} ∧
        ∑ p, f p * s.ood (k :: ks) ζ p = ∑ p, f' p * s.ood (k :: ks) ζ p
      have hu := union_le (Λ.powersetCard 2) Live (s.dO (k :: ks)) (by
        intro T hT
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
        have sub := (mem_powersetCard.mp hT).1
        apply h.2.1 (a - b) (sub_mem (hm a (sub (by simp))) (hm b (sub (by simp)))) (sub_ne_zero.mpr hab)
        intro z hz
        simp only [mem_filter] at hz
        obtain ⟨f, f', hne, e, e'⟩ := hz.2
        have ha : a ∈ ({f, f'} : Finset _) := e ▸ by simp
        have hb : b ∈ ({f, f'} : Finset _) := e ▸ by simp
        simp only [mem_insert, mem_singleton] at ha hb
        have : ∑ p, a p * s.ood (k :: ks) z p = ∑ p, b p * s.ood (k :: ks) z p := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          exacts [rfl, e', e'.symm, rfl]
        simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr this)
      rw [card_powersetCard] at hu
      have hu' := le_trans hu (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hΛ))
      rw [mul_comm] at hu'
      refine ⟨_, by exact_mod_cast hu', fun ζ hζ => ?_⟩
      apply query_doomed h.1 _ _ uf A (s.ood (k :: ks) ζ) v (fun y => y) (fun _ => Λ) (fun _ => hΛ) (fun _ => hm) hv
      · intro _ f hf f' hf' e
        by_contra hne
        apply hζ
        simp only [mem_filter]
        refine ⟨mem_univ _, {f, f'}, mem_powersetCard.mpr ⟨?_, card_pair hne⟩, f, f', hne, rfl, e⟩
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      · intro y x gam hf
        apply folds_doomed h.2.2.head (Γ := Empty) Empty.elim (fun _ => LinearMap.id) _ k u
          (fun c p => updA (s.code (k :: ks)) A (s.ood (k :: ks) ζ) x gam (c, p))
        · rintro W G ⟨S, hS, hW⟩
          have := hf (Function.uncurry W) (mem_filter.mpr ⟨mem_univ _, S, hS, fun r => hW (.inl r)⟩)
          intro e
          exact this ((Fintype.sum_prod_type _).trans e)
        · intro r v' h'
          apply tail_doomed s ks h.2.2
          rintro f ⟨S, hS, hW⟩
          refine h' f Empty.elim ⟨S, hS, ?_⟩
          rintro (r | r)
          · exact hW r
          · exact r.elim

/-- Value of a claim T + <G,B>. -/
def evG {P : Type} [Fintype P] (G : P → F) : (F × (P → F)) →ₗ[F] F where
  toFun c := c.1 + ∑ p, G p * c.2 p
  map_add' a b := by simp [mul_add, sum_add_distrib]; ring
  map_smul' a b := by simp [mul_add, mul_sum, mul_left_comm]

/-- The commitment opening (ZK shape). pad n is the weight vector of the n-th pad (a unit vector in the protocol). -/
noncomputable def pcs {m} (s : Sched F m) (ks : List ℕ) (k0 : ℕ) (pad : ℕ → Idx m ks → F)
    (u : Cube k0 → (s.code ks).I → F) (uG : (s.code ks).I → F)
    (A : Cube k0 → Idx m ks → F) (c : F × (Idx m ks → F)) : Game :=
  folds (s.code ks) (fun n h => (h, pad n)) k0 c fun r c' =>
    rnd (F × F) ((s.code ks).Bscaled + (2 : ℕ) * (s.code ks).L) fun e l =>
      tail s ks (fun i => mle r (u · i) + l * uG i) (fun p => l * mle r (A · p) + c'.2 p)
        (e.1 + l * c'.1 + l ^ 2 * e.2)

theorem pcs_doomed {m} (s : Sched F m) (ks : List ℕ) (h : s.Good ks) (k0 : ℕ) (pad u uG A c)
    (hv : ∀ W G, (s.code ks).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) →
      ∑ r, ∑ p, W r p * A r p ≠ evG G c) : Doomed (pcs s ks k0 pad u uG A c) := by
  apply folds_doomed h.head (fun _ : Unit => uG) (fun G => evG (G ())) _ k0 u A c _
    (fun W G hW => hv W (G ()) hW)
  intro r c' h'
  apply rnd_doomed
  intro e
  obtain ⟨B, hB, hk⟩ := line_step h.head (σ := Unit) (fun _ i => mle r (u · i)) (fun _ => uG) 2
    (fun l W => ∑ p, W () p * (l * mle r (A · p) + c'.2 p) = e.1 + l * c'.1 + l ^ 2 * e.2) (by
      intro W0 W1 hW Z hZ
      have hne : _ ≠ c'.1 + ∑ p, W1 () p * c'.2 p := h' (W0 ()) W1 hW
      apply quad_roots (∑ p, W0 () p * c'.2 p - e.1)
        (∑ p, W0 () p * mle r (A · p) + ∑ p, W1 () p * c'.2 p - c'.1)
        (∑ p, W1 () p * mle r (A · p) - e.2)
      · rintro ⟨-, b, -⟩
        apply hne
        linear_combination b - (∑ p, W1 () p * c'.2 p) * (two0 (F := F))
      · intro l hl
        have e1 := hZ l hl
        have e2 := lam_inner (W0 ()) (W1 ()) (fun p => mle r (A · p)) c'.2 l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1
        linear_combination e1 - e2)
  refine ⟨B, hB, fun l hl => tail_doomed s ks h _ _ _ fun f hf => hk l hl (fun _ => f) hf⟩

/-- Non-ZK shape. -/
noncomputable def pcs0 {m} (s : Sched F m) (ks : List ℕ) (k0 : ℕ)
    (u : Cube k0 → (s.code ks).I → F) (A : Cube k0 → Idx m ks → F) (c : F) : Game :=
  folds (s.code ks) (fun _ h => h) k0 c fun r c' =>
    tail s ks (fun i => mle r (u · i)) (fun p => mle r (A · p)) c'

theorem pcs0_doomed {m} (s : Sched F m) (ks : List ℕ) (h : s.Good ks) (k0 : ℕ) (u A c)
    (hv : ∀ W, (s.code ks).In u W → ∑ r, ∑ p, W r p * A r p ≠ c) : Doomed (pcs0 s ks k0 u A c) := by
  apply folds_doomed h.head (Γ := Empty) Empty.elim (fun _ => LinearMap.id) _ k0 u A
  · rintro W G ⟨S, hS, hW⟩
    exact hv W ⟨S, hS, fun r => hW (.inl r)⟩
  · intro r v' h'
    apply tail_doomed s ks h
    rintro f ⟨S, hS, hW⟩
    refine h' f Empty.elim ⟨S, hS, ?_⟩
    rintro (r | r)
    · exact hW r
    · exact r.elim

#print axioms pcs_doomed
#print axioms pcs0_doomed
end LeafProofGame
