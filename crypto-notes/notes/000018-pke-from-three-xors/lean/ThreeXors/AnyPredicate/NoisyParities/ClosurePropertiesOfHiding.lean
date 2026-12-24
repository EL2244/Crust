import ThreeXors.AnyPredicate.NoisyParities.HidingAndSparseNoise
import Foundations.Prob.NearUniform

/-! # Rules for hidden strings

Pseudorandomness given a public part (`Hides`) passes to mixtures, independent copies, and images under local maps that
preserve uniformity. The last two lemmas serve the pads: a string with few ones is a short sum of indicators, and long
uniform strings give nearly uniform elements of any finite set.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoisyTools
open Pke Pke.Keys Finset

theorem err_nonneg (L : ℕ) : 0 ≤ err L := by unfold err; positivity

theorem err_eq (L : ℕ) : err L = 1 / 2 ^ L := by unfold err; push_cast; rfl

theorem err_le {L L' : ℕ} (h : L ≤ L') : err L' ≤ err L := by
  rw [err_eq, err_eq]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- A factor of at most `2 ^ x` is absorbed by lowering the exponent by `x`. -/
theorem mul_err_le {x L L' : ℕ} {c : ℝ} (hc : c ≤ 2 ^ x) (h : x + L ≤ L') : c * err L' ≤ err L := by
  refine (mul_le_mul_of_nonneg_right hc (err_nonneg _)).trans ?_
  rw [err_eq, err_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two h

theorem err_add_err (L : ℕ) : err (L + 1) + err (L + 1) = err L := by
  rw [err_eq, err_eq, pow_succ]; field_simp; ring

/-- Composition with a map of size at most 2^x for each output bit raises the exponent of the size by at most x + 2. -/
theorem local_map_size_le {x L L' t : ℕ} (ht : t ≤ 2 ^ x) (h : L + x + 2 ≤ L') :
    2 ^ L + (2 * 2 ^ L + 1) * t ≤ 2 ^ L' := by
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h)
  have a := Nat.two_pow_pos L
  have b := Nat.two_pow_pos x
  have c : (2 * 2 ^ L + 1) * t ≤ 3 * 2 ^ L * 2 ^ x := Nat.mul_le_mul (by omega) ht
  have d : 2 ^ L ≤ 2 ^ L * 2 ^ x := Nat.le_mul_of_pos_right _ b
  rw [pow_add, pow_add]
  rw [mul_assoc] at c
  omega

theorem indist_congr {α : Type} [Bits α] {μ ν μ' ν' : Law α} {s : ℕ} {ε : ℝ} (h : μ ≈[s, ε] ν) (l : μ = μ')
    (r : ν = ν') : μ' ≈[s, ε] ν' := l ▸ r ▸ h

section Hides
variable {Ω Ω' Ξ α α' β β' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
  [Bits α] [Bits α'] [Bits β] [Finite β] [Nonempty β] [Bits β'] [Finite β'] [Nonempty β']
  {s s' t : ℕ} {ε ε' δ : ℝ} {P : Ω → α} {Y : Ω → β}

theorem Hides.mono (h : Hides s ε P Y) (hs : s' ≤ s) (hε : ε ≤ ε') : Hides s' ε' P Y := Indist.mono h hs hε

theorem Hides.congr {P' : Ω → α} {Y' : Ω → β} (h : Hides s ε P Y) (hP : ∀ ω, P' ω = P ω) (hY : ∀ ω, Y' ω = Y ω) :
    Hides s ε P' Y' := by
  rw [funext hP, funext hY]; exact h

/-- The ideal side is the product of the distribution of the public part and the uniform distribution. -/
theorem hides_iff : Hides s ε P Y ↔ (law fun ω => (P ω, Y ω)) ≈[s, ε] (law P).prod (unif β) := by
  rw [Hides, law_pair P fun b : β => b, law_id]

/-- Only the joint distribution matters. -/
theorem Hides.of_law_eq {P' : Ω' → α} {Y' : Ω' → β} (h : Hides s ε P Y)
    (e : (law fun ω => (P' ω, Y' ω)) = law fun ω => (P ω, Y ω)) : Hides s ε P' Y' := by
  rw [hides_iff] at h ⊢
  rw [e, show law P' = law P from law_comp_congr e Prod.fst]
  exact h

/-- The coins may be computed from other coins, by any map whose output is uniform. -/
theorem Hides.comp_key (h : Hides s ε P Y) {f : Ω' → Ω} (hf : law f = unif Ω) :
    Hides s ε (fun ω => P (f ω)) fun ω => Y (f ω) :=
  h.of_law_eq (law_comp hf fun ω => (P ω, Y ω))

/-- It is enough to be indistinguishable from a uniform string beside an independent public part of any distribution μ.
This doubles the advantage. -/
theorem Hides.of_prod {μ : Law α} (h : (law fun ω => (P ω, Y ω)) ≈[s, ε] μ.prod (unif β)) : Hides s (ε + ε) P Y :=
  hides_iff.2 h.prod_map_fst

/-- General post-processing: a new public part, and a map of the hidden string that preserves the uniform distribution
for each public part. -/
theorem Hides.map_of {f : α → α'} {g : α → β → β'} (hg : ∀ a, law (g a) = unif β')
    (h : ((law fun ω => (P ω, Y ω)).map fun p => (f p.1, g p.1 p.2)) ≈[s, ε]
      (law fun p : Ω × β => (P p.1, p.2)).map fun p => (f p.1, g p.1 p.2)) :
    Hides s ε (fun ω => f (P ω)) fun ω => g (P ω) (Y ω) := by
  rw [law_map, law_map] at h
  exact indist_congr h rfl (law_comp_snd (fun ω => hg (P ω)) fun p : Ω × β' => (f (P p.1), p.2))

/-- Post-processing that only copies and negates bits, or supplies constants, costs no gates. -/
theorem Hides.map_shift (h : Hides s ε P Y) {f : α → α'} {g : α → β → β'} (hg : ∀ a, law (g a) = unif β')
    (c : IsShift fun p : α × β => (f p.1, g p.1 p.2)) : Hides s ε (fun ω => f (P ω)) fun ω => g (P ω) (Y ω) :=
  .map_of hg (Indist.map_shift h c)

/-- Post-processing with t gates for each output bit costs a factor of about 2t in size, however long the output is. -/
theorem Hides.map_local (h : Hides s ε P Y) {f : α → α'} {g : α → β → β'} (hg : ∀ a, law (g a) = unif β')
    (c : LocalCirc (fun p : α × β => (f p.1, g p.1 p.2)) t) (hs : s' + (2 * s' + 1) * t ≤ s) :
    Hides s' ε (fun ω => f (P ω)) fun ω => g (P ω) (Y ω) :=
  .map_of hg (Indist.map_local h c hs)

/-- The bits of the public part may be copied, negated, dropped or joined by constants at no cost. -/
theorem Hides.pub_shift (h : Hides s ε P Y) {f : α → α'} (c : IsShift f) : Hides s ε (fun ω => f (P ω)) Y :=
  h.map_shift (g := fun _ b => b) (fun _ => law_id) ((c.comp IsShift.id.fst).prodMk IsShift.id.snd)

/-- The public part is replaced by a local function of it. -/
theorem Hides.pub_local (h : Hides s ε P Y) {f : α → α'} (c : LocalCirc f t) (hs : s' + (2 * s' + 1) * t ≤ s) :
    Hides s' ε (fun ω => f (P ω)) Y :=
  h.map_local (g := fun _ b => b) (fun _ => law_id) ((c.comp_proj IsProj.id.fst).prodMk IsProj.id.snd.localCirc) hs

/-- Hiding is preserved under a uniform mixture. -/
theorem Hides.mix {P : Ξ → Ω → α} {Y : Ξ → Ω → β} (h : ∀ ξ, Hides s ε (P ξ) (Y ξ)) :
    Hides s ε (fun p : Ξ × Ω => P p.1 p.2) fun p => Y p.1 p.2 :=
  indist_congr (Indist.law_prod (X := fun p : Ξ × Ω => (P p.1 p.2, Y p.1 p.2))
    (Y := fun p : Ξ × Ω × β => (P p.1 p.2.1, p.2.2)) h) rfl
    (law_equiv (Equiv.prodAssoc Ξ Ω β) fun p : Ξ × Ω × β => (P p.1 p.2.1, p.2.2)).symm

/-- `Hides.mix`, with the mixing coins second. -/
theorem Hides.mix' {P : Ω → Ξ → α} {Y : Ω → Ξ → β} (h : ∀ ξ, Hides s ε (P · ξ) (Y · ξ)) :
    Hides s ε (fun p : Ω × Ξ => P p.1 p.2) fun p => Y p.1 p.2 :=
  (Hides.mix h).comp_key (f := fun p : Ω × Ξ => (p.2, p.1)) (law_bijective (Equiv.prodComm Ω Ξ).bijective)

/-- Independent copies are hidden given all their public parts. The advantages add up. -/
theorem Hides.pi (ι : Type) [Fintype ι] (h : Hides s ε P Y) :
    Hides s (Fintype.card ι * ε) (fun (ω : ι → Ω) i => P (ω i)) fun ω i => Y (ω i) := by
  have all := (Indist.pi (ι := ι) (K := fun _ => Ω) (K' := fun _ => Ω × β) (X := fun _ ω => (P ω, Y ω))
    (Y := fun _ p => (P p.1, p.2)) fun _ => h).map_proj
    (f := fun y : ι → α × β => (fun i => (y i).1, fun i => (y i).2)) (by fun_prop)
  rw [law_map, law_map, sum_const, card_univ, nsmul_eq_mul] at all
  exact indist_congr all rfl (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Ω) fun _ => β)
    fun p : (ι → Ω) × (ι → β) => (fun i => P (p.1 i), p.2))

/-- Changing a generator on an event of probability δ raises the advantage by at most δ. -/
theorem pseudorandom_of_bad {G G' : Ω → β} (h : Pseudorandom s ε G) {bad : Ω → Prop} (rare : (unif Ω).pr bad ≤ δ)
    (e : ∀ ω, ¬bad ω → G' ω = G ω) : Pseudorandom s (ε + δ) G' := by
  have c : Close ((unif Ω).pr bad) (law G') (law G) :=
    Close.of_bad (unif Ω) (f := fun ω => .pure (G' ω)) (g := fun ω => .pure (G ω)) fun ω hω => by rw [e ω hω]
  exact (((c.mono rare).indist (s := s)).trans h).mono le_rfl (add_comm ..).le

/-- Coins that are δ-close to uniform raise the advantage by at most δ. -/
theorem pseudorandom_of_close {G : Ω → β} (h : Pseudorandom s ε G) {φ : Ω' → Ω} (c : Close δ (law φ) (unif Ω)) :
    Pseudorandom s (ε + δ) fun ω => G (φ ω) :=
  (((c.map G).indist (s := s)).trans h).mono le_rfl (add_comm ..).le
end Hides

section Thin
variable {Ω Ξ A : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {δ : ℝ}

/-- A mixture of sparse noises is sparse. -/
theorem Thin.mix {e : Ξ → Ω → A → F2} (h : ∀ ξ, Thin δ (e ξ)) : Thin δ fun p : Ξ × Ω => e p.1 p.2 := fun a =>
  (pr_unif_prod _).trans_le (Law.ex_le_const _ fun ξ => h ξ a)

end Thin

/-- A string with at most J ones is the sum of the indicators of a list of J positions, some of which may be empty. -/
theorem exists_list_of_ones (T : Type) [Fintype T] [DecidableEq T] (J : ℕ) : ∃ list : (T → F2) → Fin J → Option T,
    ∀ v : T → F2, #{τ | v τ = 1} ≤ J → ∀ τ, v τ = ∑ j, if list v j = some τ then 1 else 0 := by
  classical
  have one (v : T → F2) :
      ∃ l : Fin J → Option T, #{τ | v τ = 1} ≤ J → ∀ τ, v τ = ∑ j, if l j = some τ then 1 else 0 := by
    by_cases h : #{τ | v τ = 1} ≤ J
    swap
    · exact ⟨fun _ => none, fun h' => absurd h' h⟩
    -- Give each one of v its own place in the list.
    obtain ⟨ι⟩ : Nonempty ({τ // v τ = 1} ↪ Fin J) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact h)
    refine ⟨Function.extend ι (fun τ => some τ.1) fun _ => none, fun _ τ => ?_⟩
    -- The position τ is listed only if v is 1 there, and then only once.
    have at' (j) (hj : Function.extend ι (fun τ => some τ.1) (fun _ => none) j = some τ) :
        ∃ h : v τ = 1, j = ι ⟨τ, h⟩ := by
      by_cases r : ∃ σ, ι σ = j
      · obtain ⟨σ, rfl⟩ := r
        rw [ι.injective.extend_apply] at hj
        obtain rfl := Option.some.inj hj
        exact ⟨σ.2, rfl⟩
      · rw [Function.extend_apply' _ _ _ r] at hj
        exact nomatch hj
    by_cases hv : v τ = 1
    · rw [Fintype.sum_eq_single (ι ⟨τ, hv⟩) fun j hj => ite_eq_right fun e => hj (at' j e).2, ι.injective.extend_apply,
        ite_eq_left rfl, hv]
    · rw [sum_eq_zero fun j _ => ite_eq_right fun e => hv (at' j e).1]
      exact F2.ne_one_iff.1 hv
  exact Classical.axiomOfChoice one

/-- Long uniform strings give nearly uniform coins in any finite set. -/
theorem exists_round (Ω : Type) [Finite Ω] [Nonempty Ω] (T : ℕ) :
    ∃ lam₀, ∀ lam ≥ lam₀, ∃ φ : V lam → Ω, Close (1 / 2 ^ T) (law φ) (unif Ω) := by
  classical
  have := Fintype.ofFinite Ω
  refine ⟨2 * (2 ^ T) ^ 2 * (1 + Fintype.card Ω + 1), fun lam hlam => ?_⟩
  -- A random map gets the probability of every event nearly right, by a union bound over the events.
  have rare := Rare.exists_mem (T := 1) (k := Fintype.card Ω) (univ : Finset (Finset Ω)) (by simp)
    (Q := fun E (X : V lam → Ω) => 1 / ((2 ^ T : ℕ) : ℝ) < |((unif (V lam)).pr fun k => X k ∈ E) - (unif Ω).pr (· ∈ E)|)
    fun E _ => rare_lt_abs_pr_sub (· ∈ E) (Nat.two_pow_pos T) (by
      simpa using le_trans hlam Nat.lt_two_pow_self.le)
  obtain ⟨φ, hφ⟩ := exists_not_of_rare rare
  refine ⟨φ, fun E => ?_⟩
  have := not_lt.1 fun h => hφ ⟨univ.filter E, mem_univ _, h⟩
  simpa using this

end NoisyTools
