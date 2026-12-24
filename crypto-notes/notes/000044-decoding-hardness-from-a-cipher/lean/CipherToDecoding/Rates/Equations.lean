import CipherToDecoding.Rates.Basic
import Shared.Cryptography.Noise.SearchToDecision

/-!
# The standard reductions between systems of linear equations

Lemma 13.2. Search reduces to decision, and a hard system stays hard when the secret is moved by an injective affine map
and the equations by a surjective one. The second rule deletes rows, appends columns, permutes and changes bases.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

/-- For a secret `e` and a noise `ν` drawn from `μ`, the equations `(A, A e + ν)` with a uniform `A`, together with
`e`. -/
def noisy {Q C : Type} [Finite Q] [Fintype C] (μ : Law ((C → F2) × (Q → F2))) :
    Law ((Matrix Q C F2 × (Q → F2)) × (C → F2)) :=
  μ.bind fun p => law fun A : Matrix Q C F2 => ((A, A *ᵥ p.1 + p.2), p.1)

theorem noisy_bind {A Q C : Type} [Finite Q] [Fintype C] (ρ : Law A) (μ : A → Law ((C → F2) × (Q → F2))) :
    noisy (ρ.bind μ) = ρ.bind fun a => noisy (μ a) :=
  Law.bind_bind _ _ _

/-! ## Rules for search problems -/

section Search
variable {A X Y : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] {f : ∀ s, A s → Law (X s × Y s)}

/-- A problem stays hard when what is given is processed in an easy way. -/
theorem hard_map {X' : ℕ → Type} [∀ s, Bits (X' s)] {μ : ∀ s, Law (X s × Y s)} (h : Hard μ) {g : ∀ s, X s → X' s}
    (easy : Easy g) : Hard fun s => (μ s).map fun p => (g s p.1, p.2) :=
  fun _ hF => h _ (hF.comp easy)

/-- A mixture of hard problems is hard. -/
theorem hard_bind (ρ : ∀ s, Law (A s))
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (ρ s).support) → Hard fun s => f s (a s)) : Hard fun s => (ρ s).bind (f s) :=
  fun F hF => Negl.ex ρ (ε := fun s a => (f s a).pr fun p => F s p.1 = p.2) fun a ha => h a ha F hF

/-- A mixture is hard if all but a negligible part of it is. -/
theorem hard_bind_of_good [∀ s, Faithful (Y s)] [Short Y] (ρ : ∀ s, Law (A s)) (good : ∀ s, A s → Prop)
    (rare : Negl fun s => (ρ s).pr (¬good s ·))
    (h : ∀ a : ∀ s, A s, (∀ᶠ s in atTop, good s (a s)) → Hard fun s => f s (a s)) :
    Hard fun s => (ρ s).bind (f s) := by
  refine (hard_bind (f := f) (fun s => (ρ s).cond (good s)) fun a ha => h a ?_).of_alike
    (.of_close rare (.of_forall fun s => ((close_cond _ _).bind_left _).symm))
  filter_upwards [rare.le_const (c := 1 / 2) (by norm_num)] with s rare
  rw [Law.pr_not] at rare
  exact ((Law.mem_support_cond (by linarith)).1 (ha s)).2

/-- A hard problem stays hard on an event of probability `2 ^ (-O(s))`. -/
theorem exists_hard_of_likely (μ : ∀ s, Law (A s)) (h : Hard fun s => (μ s).bind (f s)) {good : ∀ s, A s → Prop}
    {c : ℕ → ℕ} (hc : Feasible c) (likely : ∀ᶠ s in atTop, 1 ≤ c s * (μ s).pr (good s)) :
    ∃ ν : ∀ s, Law (A s), (∀ᶠ s in atTop, ∀ a ∈ (ν s).support, good s a) ∧ Hard fun s => (ν s).bind (f s) := by
  refine ⟨_, likely.mono fun s likely a ha => ((Law.mem_support_cond ?_).1 ha).2,
    h.of_dense ((DenseIn.cond hc likely).bind f)⟩
  refine (Law.pr_nonneg _ _).lt_of_ne fun zero => ?_
  rw [← zero, mul_zero] at likely
  linarith

/-- Multiplying the scale by a constant does not change what is hard. -/
theorem hard_rescale {μ : ∀ s, Law (X s × Y s)} (h : Hard μ) {a : ℕ} (pos : 0 < a) : Hard fun s => μ (a * s) := by
  rintro F ⟨S, ⟨b, hS⟩, hF⟩
  refine .of_le_inv_two_pow fun c => ?_
  have grows : Tendsto (a * ·) atTop atTop := tendsto_id.const_mul_atTop' pos
  filter_upwards [grows.eventually (h.unpredictable (.two_pow_mul (b + c)) (.of_forall fun _ => Nat.two_pow_pos _)),
    hS, hF] with s h hS hF
  have le {d : ℕ} (hd : d ≤ b + c) : 2 ^ (d * s) ≤ 2 ^ ((b + c) * (a * s)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hd (Nat.le_mul_of_pos_left s pos))
  exact (h _ (hF.mono (hS.trans (le (by omega))))).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le (d := c) (by omega)))

end Search

/-! ## Rules for pseudorandomness -/

section Pseudorandom
variable {A X Y Y' : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (Y' s)] [∀ s, Finite (Y s)]
  [∀ s, Nonempty (Y s)] [∀ s, Finite (Y' s)] [∀ s, Nonempty (Y' s)]

omit [∀ s, Finite (Y s)] [∀ s, Nonempty (Y s)] in
/-- An easy map with independent coins. -/
theorem alike_bind_map {μ ν : ∀ s, Law (X s)} (h : μ ≋ ν) (ρ : ∀ s, Law (A s)) (f : ∀ s, A s → X s → Y s)
    (easy : ∀ a : ∀ s, A s, Easy fun s => f s (a s)) :
    (fun s => (ρ s).bind fun a => (μ s).map (f s a)) ≋ fun s => (ρ s).bind fun a => (ν s).map (f s a) :=
  .bind ρ fun a _ => h.map (easy a)

/-- One half of a pseudorandom pair is pseudorandom given the other. -/
theorem hidden_assoc {μ : ∀ s, Law (X s × Y s × Y' s)} (h : Hidden μ) :
    Hidden fun s => (μ s).map fun p => ((p.1, p.2.1), p.2.2) := by
  refine .of_alike_prod (π := fun s => ((μ s).map Prod.fst).prod (unif (Y s)))
    ((Alike.map h ((Easy.id.fst.prodMk Easy.id.snd.fst).prodMk Easy.id.snd.snd)).congr (fun _ => rfl) fun s => ?_)
  same_law φ
  simp only [ex_unif_pair]

/-- The hidden value may be mixed with coins in any easy way that keeps a uniform value uniform. -/
theorem hidden_mix {μ : ∀ s, Law (X s × Y s)} (h : Hidden μ) (ρ : ∀ s, Law (A s)) (g : ∀ s, A s → Y s → Y' s)
    (easy : ∀ a : ∀ s, A s, Easy fun s => g s (a s))
    (uniform : ∀ᶠ s in atTop, ∀ φ, (unif (Y' s)).ex φ = (ρ s).ex fun a => (unif (Y s)).ex fun y => φ (g s a y)) :
    Hidden fun s => (ρ s).bind fun a => (μ s).map fun p => (p.1, g s a p.2) := by
  refine .of_alike_prod (π := fun s => (μ s).map Prod.fst) ((alike_bind_map h ρ (fun s a p => (p.1, g s a p.2))
    fun a => Easy.id.fst.prodMk ((easy a).comp Easy.id.snd)).trans
    (.of_eventually_eq (uniform.mono fun s uniform => ?_)))
  same_law φ
  draw p from μ s
  exact (uniform fun y => φ (p.1, y)).symm

end Pseudorandom

/-- Anything that is known may be added to a pseudorandom value. -/
theorem hidden_add {X X' Y : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (X' s)] [∀ s, Bits (Y s)] [∀ s, AddCommGroup (Y s)]
    [∀ s, LinearBits (Y s)] [∀ s, Finite (Y s)] [Short Y] {μ : ∀ s, Law (X s × Y s)} (h : Hidden μ)
    {f : ∀ s, X s → X' s} {g : ∀ s, X s → Y s} (hf : Easy f) (hg : Easy g) :
    Hidden fun s => (μ s).map fun p => (f s p.1, p.2 + g s p.1) :=
  h.map hf (Easy.id.snd.add (hg.comp Easy.id.fst)) (.of_forall fun s x => law_add_right (g s x))

/-! ## Search to decision -/

variable {Ω Z C C' Q Q' J : ℕ → Type} [∀ s, Bits (Z s)] [∀ s, Fintype (C s)] [∀ s, Fintype (C' s)]
  [∀ s, Fintype (Q s)] [∀ s, Fintype (Q' s)] [∀ s, Fintype (J s)] [Few C] [Few C'] [Few Q] [Few Q']

/-- **Lemma 13.2(a),** with side information `z`. -/
theorem hidden_of_hard {ρ : ∀ s, Law (Ω s)} {z : ∀ s, Ω s → Z s} {e : ∀ s, Ω s → C s → F2} {ν : ∀ s, Ω s → Q s → F2}
    (h : Hard fun s => (ρ s).bind fun ω =>
      law fun A : Matrix (Q s) (C s) F2 => ((z s ω, A, A *ᵥ e s ω + ν s ω), e s ω)) :
    Hidden fun s => (ρ s).bind fun ω => law fun A : Matrix (Q s) (C s) F2 => (z s ω, A, A *ᵥ e s ω + ν s ω) := by
  refine .of_alike_prod (π := fun s => (ρ s).map (z s)) (.of_indist (.const 1) fun S hS pos => ?_)
  filter_upwards [h.unpredictable (S := fun s => (S s + card (Q s) + card (C s) + 2) ^ 23) (by feasible)
    (.of_forall fun _ => by positivity)] with s h
  rw [Nat.cast_pow] at h
  refine (Noise.search_to_decision_pow h (by omega) (by omega) (by omega)).mono (by omega) ?_
  rw [Nat.cast_one]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 (pos s)) (Nat.cast_le.2 (by omega))

/-- **Lemma 13.2(a).** If the secret is hard to find, the equations look uniform. -/
theorem alike_of_hard {μ : ∀ s, Law ((C s → F2) × (Q s → F2))} (h : Hard fun s => noisy (μ s)) :
    (fun s => (noisy (μ s)).map Prod.fst) ≋ fun _ => unif _ :=
  (hidden_of_hard (ρ := μ) (z := fun _ _ => ()) (e := fun _ => Prod.fst) (ν := fun _ => Prod.snd)
    fun _ hF => h _ (hF.comp ((Easy.const fun _ => ()).prodMk .id))).snd

/-! ## Moving the secret and the equations -/

section Linear
variable {C C' Q Q' : Type} [Fintype C] [Fintype C'] [Fintype Q] [Fintype Q']

omit [Fintype C'] in
/-- An additive map of bit vectors is multiplication by a matrix. -/
theorem exists_matrix (f : (C → F2) →+ C' → F2) : ∃ M : Matrix C' C F2, ⇑f = M.mulVec := by
  classical
  exact ⟨LinearMap.toMatrix' (F2.linearMap f), funext fun v => by simp⟩

/-- From a uniform matrix `A` and fresh coins `B` we can make a uniform matrix `A'` with `A' G = P A`. -/
theorem exists_resampling [DecidableEq C] (P : Matrix Q' Q F2) (G : Matrix C' C F2) :
    ∃ (L : Matrix C C' F2) (K : Matrix C' C' F2), Surjective P.mulVec → Injective G.mulVec →
      L * G = 1 ∧ K * G = 0 ∧ ∀ φ : Matrix Q' C' F2 → ℝ, (unif _).ex φ =
        (unif (Matrix Q' C' F2)).ex fun B => (unif (Matrix Q C F2)).ex fun A => φ (P * A * L + B * K) := by
  classical
  by_cases h : Surjective P.mulVec ∧ Injective G.mulVec
  · obtain ⟨P', hP⟩ := mulVec_surjective_iff_exists_right_inverse.1 h.1
    obtain ⟨L, hL⟩ := exists_left_inverse h.2
    refine ⟨L, 1 - G * L, fun _ _ => ⟨hL, by simp [Matrix.sub_mul, Matrix.mul_assoc, hL],
      ex_of_onto (fun (B : Matrix Q' C' F2) (A : Matrix Q C F2) => P * A * L + B * (1 - G * L)) (fun B B' A A' => ?_)
        fun A' => ⟨A', P' * A' * G, ?_⟩⟩⟩
    · simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    · simp [← Matrix.mul_assoc, hP, Matrix.mul_sub]
  · exact ⟨0, 0, fun a b => (h ⟨a, b⟩).elim⟩

end Linear

/-- A hard system stays hard under an injective affine map of the secret and a surjective one of the equations. -/
theorem hard_transport {μ : ∀ s, Law ((C s → F2) × (Q s → F2))} (h : Hard fun s => noisy (μ s))
    (G : ∀ s, (C s → F2) →+ C' s → F2) (P : ∀ s, (Q s → F2) →+ Q' s → F2) (e₀ : ∀ s, C' s → F2) (ν₀ : ∀ s, Q' s → F2)
    (inj : ∀ᶠ s in atTop, Injective (G s)) (onto : ∀ᶠ s in atTop, Surjective (P s)) :
    Hard fun s => noisy ((μ s).map fun p => (G s p.1 + e₀ s, P s p.2 + ν₀ s)) := by
  classical
  choose G' hG using fun s => exists_matrix (G s)
  choose P' hP using fun s => exists_matrix (P s)
  simp only [hG, hP] at inj onto ⊢
  choose L K good using fun s => exists_resampling (P' s) (G' s)
  let new (s) (B : Matrix (Q' s) (C' s) F2) (A : Matrix (Q s) (C s) F2) := P' s * A * L s + B * K s
  have easy (B : ∀ s, Matrix (Q' s) (C' s) F2) : Easy fun s => new s (B s) :=
    (((Easy.const P').matMul .id).matMul (.const L)).add (.const _)
  refine (Hard.reduce (π := fun s => (μ s).prod (unif (Matrix (Q s) (C s) F2)))
    (x := fun _ ω => (ω.2, ω.2 *ᵥ ω.1.1 + ω.1.2)) (y := fun _ ω => ω.1.1) h (fun s => unif (Matrix (Q' s) (C' s) F2))
    (fun s B x => (new s B x.1, P' s *ᵥ x.2 + new s B x.1 *ᵥ e₀ s + ν₀ s)) (fun s _ ω => G' s *ᵥ ω.1.1 + e₀ s)
    (fun s _ z => L s *ᵥ (z.2 + -e₀ s))
    (fun B => ((easy B).comp Easy.id.fst).prodMk
      ((((Easy.const P').mulVec Easy.id.snd).add (((easy B).comp Easy.id.fst).mulVec (.const e₀))).add (.const ν₀)))
    (fun _ => (Easy.const L).mulVec (Easy.id.snd.add (.const _))) ?_).of_alike (.of_eventually_eq ?_)
  · filter_upwards [inj, onto] with s inj onto B _ ω _
    simp [mulVec_mulVec, (good s onto inj).1]
  · filter_upwards [inj, onto] with s inj onto
    obtain ⟨hL, hK, uniform⟩ := good s onto inj
    unfold noisy
    same_law φ
    draw p from μ s
    refine ((uniform _).trans (Law.ex_congr _ fun B => Law.ex_congr _ fun A => ?_)).symm
    have key : new s B A * G' s = P' s * A := by simp [new, Matrix.add_mul, Matrix.mul_assoc, hL, hK]
    refine congrArg (fun b => φ ((new s B A, b), _)) (?_ : new s B A *ᵥ _ + _ = _)
    simp only [mulVec_add, mulVec_mulVec, key]
    abel

/-- The same for a pseudorandom system with many secrets. -/
theorem hidden_transport {ρ : ∀ s, Law (Ω s)} {X : ∀ s, Ω s → Matrix (C s) (J s) F2}
    {N : ∀ s, Ω s → Matrix (Q s) (J s) F2}
    (h : Hidden fun s => (ρ s).bind fun ω => law fun A : Matrix (Q s) (C s) F2 => (A, A * X s ω + N s ω))
    (G : ∀ s, Matrix (C' s) (C s) F2) (inj : ∀ᶠ s in atTop, Injective (G s).mulVec) :
    Hidden fun s => (ρ s).bind fun ω => law fun A : Matrix (Q s) (C' s) F2 => (A, A * (G s * X s ω) + N s ω) := by
  classical
  choose L K good using fun s => exists_resampling (1 : Matrix (Q s) (Q s) F2) (G s)
  refine (Hidden.bind (fun s => unif (Matrix (Q s) (C' s) F2))
    (f := fun s B => (ρ s).bind fun ω => law fun A : Matrix (Q s) (C s) F2 => (A * L s + B * K s, A * X s ω + N s ω))
    fun B _ => ?_).of_alike (.of_eventually_eq (inj.mono fun s inj => ?_))
  · exact (h.map_side ((Easy.id.matMul (.const L)).add (.const fun s => B s * K s))).congr (by same_draws)
  obtain ⟨hL, hK, uniform⟩ := good s (fun v => ⟨v, one_mulVec v⟩) inj
  same_law φ
  draw ω from ρ s
  refine (uniform _).trans (Law.ex_congr _ fun B => Law.ex_congr _ fun A => ?_)
  have key : (A * L s + B * K s) * G s = A := by simp [Matrix.add_mul, Matrix.mul_assoc, hL, hK]
  simp only [Matrix.one_mul, ← Matrix.mul_assoc, key]

end CipherToDecoding.Rates
