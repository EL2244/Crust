import PlainMinRank.Rules.Mimics

/-!
# Describing an element without revealing it

Adding a pad to an element `T` and publishing the sum, together with the pad's public elements, gives a short list whose span
contains `T` up to noise, and which says nothing about `T`. Such *descriptions* can be multiplied, and what is left over can be
described in its turn. A description of a uniform element is again a pad.
-/

noncomputable section
namespace PlainMinRank
open Complexity
open scoped Pointwise

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]

/-- The sums of at most `n` elements of `A`. -/
abbrev sumsOf (n : ℕ) (A : Set V) : Set V := n • insert 0 A

section Sums
variable {n n' : ℕ} {A : Set V} {x y : V}

theorem add_mem_sumsOf (h : x ∈ sumsOf n A) (h' : y ∈ sumsOf n' A) : x + y ∈ sumsOf (n + n') A :=
  (add_nsmul (insert 0 A) n n').ge (Set.add_mem_add h h')

theorem mem_sumsOf_two {z : V} (x y : V) (eq : z = x + y) (hx : x ∈ A) (hy : y ∈ A) : z ∈ sumsOf 2 A :=
  (two_nsmul (insert 0 A)).ge ⟨x, .inr hx, y, .inr hy, eq.symm⟩

theorem map_mem_sumsOf {B : Set W} (f : V →+ W) (h : x ∈ sumsOf n A) (maps : ∀ y ∈ A, f y ∈ B) : f x ∈ sumsOf n B := by
  refine Set.nsmul_subset_nsmul_left ?_ ((Set.image_nsmul f _ n).le ⟨x, h, rfl⟩)
  rw [Set.image_insert_eq, map_zero]
  exact Set.insert_subset_insert (Set.image_subset_iff.2 maps)

theorem sumsOf_sumsOf {N : ℕ} (le : n' * n ≤ N) : sumsOf n (sumsOf n' A) ⊆ sumsOf N A := by
  rw [sumsOf, Set.insert_eq_of_mem (Set.zero_mem_nsmul (Set.mem_insert 0 A)), ← mul_nsmul]
  exact Set.nsmul_subset_nsmul_right (Set.mem_insert 0 A) le

end Sums

variable [Module F2 V] [Module F2 W] [Module F2 U]

/-- Each `T` in `A` is, up to an element of `B`, a combination of a random list of at most `K` elements, which cannot be told
from a list that does not depend on `T`. The advantage is `K ε`, so that it need not be tracked separately. -/
def Tests.Describes (𝒟 : Tests) (ε : ℝ) (K : ℕ) (A B : Set V) : Prop :=
  0 ≤ ε ∧ ∃ (ι : Type) (_ : Fintype ι) (ρ : Law (ι → V)), Fintype.card ι ≤ K ∧
    ∀ T ∈ A, 𝒟.Mimics (K * ε) ρ {P | ∃ E ∈ B, T + E ∈ code P}

namespace Tests.Describes
variable {𝒟 : Tests} {ε : ℝ} {K K' : ℕ} {A A' B B' C : Set V}

theorem of_subset (hε : 0 ≤ ε) (h : ∀ T ∈ A, T ∈ B) : 𝒟.Describes ε K A B :=
  ⟨hε, Fin K, inferInstance, .pure 0, by simp, fun T hT => .of_support (by positivity) fun _ _ =>
    ⟨T, h T hT, by rw [ZModModule.add_self]; exact zero_mem _⟩⟩

/-- To describe `T`, it suffices that `T` is noise already, or that one summand of `T` can be described and the rest is noise. -/
theorem adapt (h : 𝒟.Describes ε K A B) (le : K ≤ K')
    (cases : ∀ T ∈ A', T ∈ B' ∨ ∃ T₀ ∈ A, ∃ rest, T = T₀ + rest ∧ ∀ E ∈ B, E + rest ∈ B') : 𝒟.Describes ε K' A' B' := by
  obtain ⟨hε, ι, _, ρ, card, h⟩ := h
  refine ⟨hε, ι, inferInstance, ρ, card.trans le, fun T hT => ?_⟩
  obtain noise | ⟨T₀, h₀, rest, rfl, maps⟩ := cases T hT
  · exact .of_support (by positivity) fun _ _ => ⟨T, noise, by rw [ZModModule.add_self]; exact zero_mem _⟩
  · refine ((h T₀ h₀).mono (by gcongr)).weaken fun P ⟨E, hE, mem⟩ => ⟨_, maps E hE, ?_⟩
    rwa [show T₀ + rest + (E + rest) = T₀ + E by cancel_pairs]

theorem mono (h : 𝒟.Describes ε K A B) (le : K ≤ K') (hA : ∀ T ∈ A', T ∈ A) (hB : ∀ E ∈ B, E ∈ B') :
    𝒟.Describes ε K' A' B' :=
  h.adapt le fun T hT => .inr ⟨T, hA T hT, 0, (add_zero T).symm, fun E hE => (add_zero E).symm ▸ hB E hE⟩

/-- What is left over can be described in its turn. -/
theorem trans (h : 𝒟.Describes ε K A B) (h' : 𝒟.Describes ε K' B C) : 𝒟.Describes ε (K + K') A C := by
  obtain ⟨hε, ι, _, ρ, card, h⟩ := h
  obtain ⟨-, ι', _, ρ', card', h'⟩ := h'
  refine ⟨hε, ι ⊕ ι', inferInstance, _, by simp; omega, fun T hT =>
    ((h T hT).combine (ε' := K' * ε) (ρ' := ρ') (fun P P' => Sum.elim P P') ?_).mono (by push_cast; linarith)⟩
  refine fun P ⟨E, hE, mem⟩ => (h' E hE).weaken fun P' ⟨E', hE', mem'⟩ => ⟨E', hE', ?_⟩
  rw [show T + E' = T + E + (E + E') by cancel_pairs]
  exact add_mem (code_le (fun i => self_mem_code (Sum.elim P P') (.inl i)) mem)
    (code_le (fun i => self_mem_code (Sum.elim P P') (.inr i)) mem')

/-- The description does not reveal which of several sets the element comes from. -/
theorem union {A : ℕ → Set V} (hε : 0 ≤ ε) (n : ℕ) (h : ∀ i < n, 𝒟.Describes ε K (A i) B) :
    𝒟.Describes ε (n * K) {T | ∃ i < n, T ∈ A i} B := by
  induction n with
  | zero => exact of_subset hε (by simp)
  | succ n ih =>
    rw [Nat.succ_mul]
    refine trans (B := {T | T ∈ B ∨ T ∈ A n}) ((ih fun i hi => h i (by omega)).adapt le_rfl ?_) ((h n (by omega)).adapt le_rfl ?_)
    · rintro T ⟨i, hi, hT⟩
      obtain rfl | lt := (Nat.le_of_lt_succ hi).eq_or_lt
      exacts [.inl (.inr hT), .inr ⟨T, ⟨i, lt, hT⟩, 0, by simp, fun E hE => .inl (by simpa using hE)⟩]
    · exact fun T hT => hT.imp_right fun hT => ⟨T, hT, 0, by simp, by simp⟩

/-- A sum is described term by term. -/
theorem add (h : 𝒟.Describes ε K A B) (h' : 𝒟.Describes ε K' A' B') : 𝒟.Describes ε (K + K') (A + A') (B + B') := by
  refine trans (B := B + A') (h.adapt le_rfl ?_) (h'.adapt le_rfl ?_) <;> rintro _ ⟨x, hx, y, hy, rfl⟩
  · exact .inr ⟨x, hx, y, rfl, fun E hE => ⟨E, hE, y, hy, rfl⟩⟩
  · exact .inr ⟨y, hy, x, add_comm x y, fun E hE => ⟨x, hx, E, hE, add_comm x E⟩⟩

theorem sums (h : 𝒟.Describes ε K A B) (n : ℕ) : 𝒟.Describes ε (n * K) (sumsOf n A) (sumsOf n B) := by
  have term : 𝒟.Describes ε K (insert 0 A) (insert 0 B) :=
    h.adapt le_rfl fun T => Or.imp .inl fun hT => ⟨T, hT, 0, by simp, fun E hE => by simp [hE]⟩
  induction n with
  | zero => exact of_subset h.1 fun _ h => h
  | succ n ih => simpa only [sumsOf, succ_nsmul, Nat.succ_mul] using ih.add term

theorem map {A' B' : Set W} (h : 𝒟.Describes ε K A B) (f : V →+ W) (hA : ∀ T ∈ A', ∃ T₀ ∈ A, f T₀ = T)
    (hB : ∀ E ∈ B, f E ∈ B') : 𝒟.Describes ε K A' B' := by
  obtain ⟨hε, ι, _, ρ, card, h⟩ := h
  refine ⟨hε, ι, inferInstance, ρ.map fun P i => f (P i), card, fun T hT => ?_⟩
  obtain ⟨T₀, h₀, rfl⟩ := hA T hT
  refine (h T₀ h₀).map _ fun P ⟨E, hE, mem⟩ => ⟨f E, hB E hE, ?_⟩
  exact map_add f T₀ E ▸ map_mem_of_mem_code f (self_mem_code fun i => f (P i)) mem

/-- **Multiplying out.** A product is described by the products of the elements that describe its two factors. -/
theorem mul {A' B' : Set W} {A'' B'' : Set U} (h : 𝒟.Describes ε K A B) (h' : 𝒟.Describes ε K' A' B') (two : 2 ≤ K)
    (two' : 2 ≤ K') (b : V →+ W →+ U) (factors : ∀ T'' ∈ A'', ∃ T ∈ A, ∃ T' ∈ A', T'' = b T T' ∧
      ∀ E ∈ B, ∀ E' ∈ B', b E (T' + E') + b T E' ∈ B'') : 𝒟.Describes ε (K * K') A'' B'' := by
  obtain ⟨hε, ι, _, ρ, card, h⟩ := h
  obtain ⟨-, ι', _, ρ', card', h'⟩ := h'
  refine ⟨hε, ι × ι', inferInstance, ρ.bind fun P => ρ'.map fun P' i => b (P i.1) (P' i.2),
    by simpa using Nat.mul_le_mul card card', fun T'' hT'' => ?_⟩
  obtain ⟨T, hT, T', hT', rfl, noise⟩ := factors T'' hT''
  refine ((h T hT).combine (ε' := K' * ε) (fun P (P' : ι' → W) (i : ι × ι') => b (P i.1) (P' i.2)) ?_).mono ?_
  · refine fun P ⟨E, hE, mem⟩ => (h' T' hT').weaken fun P' ⟨E', hE', mem'⟩ => ⟨_, noise E hE E' hE', ?_⟩
    rw [show b T T' + (b E (T' + E') + b T E') = b (T + E) (T' + E') by simp only [map_add, AddMonoidHom.add_apply]; abel]
    exact map_mem_of_mem_code (b (T + E)) (fun j => map_mem_of_mem_code (b.flip (P' j))
      (fun i => self_mem_code (fun i : ι × ι' => b (P i.1) (P' i.2)) (i, j)) mem) mem'
  · rw [← add_mul, ← Nat.cast_add]
    gcongr
    exact add_le_mul' two' two

variable [Finite V]

/-- A pad describes every element. -/
theorem of_pad (h : 𝒟.Pad ε K B) : 𝒟.Describes ε (K + 1) Set.univ B := by
  have hε := h.nonneg
  obtain ⟨Ω, μ, P, s, E, hE, h⟩ := h
  let list (ω : Ω) (y : V) : Fin K ⊕ Unit → V := Sum.elim (P ω) fun _ => y
  refine ⟨hε, Fin K ⊕ Unit, inferInstance, μ.bind fun ω => law (list ω), by simp, fun T _ =>
    ⟨_, ((h.add (σ' := P) (fun _ => T) fun _ => rfl).replace list (by simp only [list]; affine)).mono
      (le_mul_of_one_le_left hε (by simp)), fun L hL => ?_⟩⟩
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hL
  refine ⟨E ω, hE ω, Sum.elim (s ω) 1, ?_⟩
  rw [codeword_sumElim, show codeword (fun _ : Unit => codeword (P ω) (s ω) + E ω + T) _ = codeword (P ω) (s ω) + E ω + T by
    rw [codeword]; simp]
  simp only [Sum.elim_inl]
  cancel_pairs

/-- The description of a uniform element is a pad. -/
theorem pad (h : 𝒟.Describes ε K Set.univ B) : 𝒟.Pad (2 * (K * ε)) K B := by
  obtain ⟨-, ι, _, ρ, card, h⟩ := h
  obtain ⟨μ, near, inside⟩ := Mimics.bind (S := {x : (ι → V) × V | ∃ E ∈ B, x.2 + E ∈ code x.1}) (unif V) fun T _ =>
    (h T trivial).map (fun P => (P, T)) fun _ h => h
  have ideal := Pseudorandom.of_uniform (𝒟 := 𝒟) (μ' := unif V) ρ (fun P => P) (Y := Prod.snd) fun _ _ => rfl
  exact .of ((ideal.of_near (μ := μ) (σ := Prod.fst) (Y := Prod.snd) (near.congr rfl (by same_law))).mono (add_zero _).le)
    Prod.fst card inside (.refl _)

end Tests.Describes
end PlainMinRank
