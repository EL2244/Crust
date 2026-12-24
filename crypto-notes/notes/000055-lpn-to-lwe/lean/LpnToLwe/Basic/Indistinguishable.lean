import LpnToLwe.Basic.Affine
import LpnToLwe.Basic.Convolution
import Shared.Cryptography.Indist

/-!
# Indistinguishability with free affine maps

`μ ≋[S, ε] ν` says that no circuit of size `S` tells `μ` from `ν` with advantage above `ε`, even after an affine map of
its choice. Since affine maps compose, an affine reduction with random advice costs nothing, and a hybrid argument only
has to count its steps. The size of the affine maps is accounted for once, in `AffIndist.of_indist`.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

variable {X Y Z Ξ ι : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- The attacker first applies an affine map to any group in which addition takes `S` gates, and then a circuit of
size `S`. -/
def AffIndist (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Bits G], HasCirc (fun p : G × G => p.1 + p.2) S →
    ∀ f : X → G, Affine f → μ.map f ≈[S, ε] ν.map f

@[inherit_doc] scoped notation:50 μ:51 " ≋[" S ", " ε "] " ν:51 => AffIndist S ε μ ν

variable {S S' : ℕ} {ε δ : ℝ} {μ ν π μ' ν' : Law X}

theorem _root_.Close.affIndist (h : Close ε μ ν) : μ ≋[S, ε] ν := fun _ _ _ _ f _ => (h.map f).indist

namespace AffIndist

theorem refl (μ : Law X) : μ ≋[S, 0] μ := fun _ _ _ _ _ _ => .refl _
theorem of_eq (h : μ = ν) : μ ≋[S, 0] ν := h ▸ refl μ
theorem symm (h : μ ≋[S, ε] ν) : ν ≋[S, ε] μ := fun G _ _ hG f hf => (h G hG f hf).symm
theorem trans (h : μ ≋[S, ε] ν) (h' : ν ≋[S, δ] π) : μ ≋[S, ε + δ] π :=
  fun G _ _ hG f hf => (h G hG f hf).trans (h' G hG f hf)
instance : Trans (AffIndist (X := X) S ε) (AffIndist S δ) (AffIndist S (ε + δ)) := ⟨trans⟩
theorem mono (h : μ ≋[S, ε] ν) (hS : S' ≤ S) (hε : ε ≤ δ) : μ ≋[S', δ] ν :=
  fun G _ _ hG f hf => (h G (hG.mono hS) f hf).mono hS hε
theorem le (h : μ ≋[S, ε] ν) (hε : ε ≤ δ) : μ ≋[S, δ] ν := h.mono le_rfl hε
theorem congr (h : μ ≋[S, ε] ν) (hμ : μ = μ') (hν : ν = ν') : μ' ≋[S, ε] ν' := hμ ▸ hν ▸ h
theorem nonneg (h : μ ≋[S, ε] ν) : 0 ≤ ε := (h Unit (IsProj.hasCirc fun j => Empty.elim j) _ (.const ())).nonneg

/-- An affine reduction. -/
theorem map (h : μ ≋[S, ε] ν) (f : X → Y) (hf : Affine f := by fun_prop) : μ.map f ≋[S, ε] ν.map f :=
  fun G _ _ hG _ hg => h G hG _ (hg.comp hf)

theorem bind_ex (ρ : Law Ξ) {f g : Ξ → Law X} {e : Ξ → ℝ} (h : ∀ ξ, f ξ ≋[S, e ξ] g ξ) :
    ρ.bind f ≋[S, ρ.ex e] ρ.bind g := fun G _ _ hG a ha => Indist.bind_ex ρ fun ξ => h ξ G hG a ha

/-- Advice can be fixed. -/
theorem bind (ρ : Law Ξ) {f g : Ξ → Law X} (h : ∀ ξ, f ξ ≋[S, ε] g ξ) : ρ.bind f ≋[S, ε] ρ.bind g := by
  simpa using bind_ex ρ h

/-- An affine reduction with random advice. -/
theorem reduce (h : μ ≋[S, ε] ν) (ρ : Law Ξ) (f : Ξ → X → Y) (hf : ∀ ξ, Affine (f ξ) := by intro; fun_prop) :
    (μ.bind fun x => ρ.map (f · x)) ≋[S, ε] ν.bind fun x => ρ.map (f · x) :=
  (bind ρ fun ξ => h.map (f ξ) (hf ξ)).congr (Law.bind_comm _ _ _) (Law.bind_comm _ _ _)

theorem add_left (h : μ ≋[S, ε] ν) (π : Law X) : π + μ ≋[S, ε] π + ν := bind π fun a => h.map (a + ·)

theorem add_right (h : μ ≋[S, ε] ν) (π : Law X) : μ + π ≋[S, ε] ν + π := by
  simpa only [add_comm π] using h.add_left π

theorem add (h : μ ≋[S, ε] ν) (h' : μ' ≋[S, δ] ν') : μ + μ' ≋[S, ε + δ] ν + ν' :=
  (h.add_right μ').trans (h'.add_left ν)

/-- A hybrid argument over the summands. -/
theorem sum (s : Finset ι) {μ ν : ι → Law X} {e : ι → ℝ} (h : ∀ i, μ i ≋[S, e i] ν i) :
    (∑ i ∈ s, μ i) ≋[S, ∑ i ∈ s, e i] ∑ i ∈ s, ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {μ' ν' : Law Y} (h : μ ≋[S, ε] ν) (h' : μ' ≋[S, δ] ν') : μ.prod μ' ≋[S, ε + δ] ν.prod ν' :=
  (h.reduce μ' fun b a => (a, b)).trans (bind ν fun a => h'.map fun b => (a, b))

/-- A hybrid argument over independent samples. -/
theorem pi [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)] {μ ν : ∀ i, Law (A i)} {e : ι → ℝ}
    (h : ∀ i, μ i ≋[S, e i] ν i) : Law.pi μ ≋[S, ∑ i, e i] Law.pi ν := by
  classical
  have split (μ : ∀ i, Law (A i)) : ∑ i, (μ i).map (AddMonoidHom.single A i) = Law.pi μ := by
    rw [← pi_map_sum μ fun i => AddMonoidHom.single A i]
    exact (Law.map_congr _ Finset.univ_sum_single).trans (Law.map_id _)
  exact (sum Finset.univ fun i => (h i).map _ (.of_hom (AddMonoidHom.single A i))).congr (split μ) (split ν)

theorem iid (h : μ ≋[S, ε] ν) (ι : Type) [Fintype ι] : μ.iid ι ≋[S, Fintype.card ι * ε] ν.iid ι := by
  simpa using pi fun _ : ι => h

/-! ## To and from ordinary indistinguishability -/

theorem indist [Bits X] (h : μ ≋[S, ε] ν) (add : HasCirc (fun p : X × X => p.1 + p.2) S) : μ ≈[S, ε] ν :=
  h X add _ .id

/-- An affine function of `n` bits takes `n` additions. -/
theorem hasCirc_of_affineIn {Ω : Type} [Bits Ω] [Bits X] [Fintype ι] {b : ι → Ω → F2} {t : ℕ} {g : Ω → X}
    (hb : ∀ i, HasCirc (b i) t) (add : HasCirc (fun p : X × X => p.1 + p.2) S) (hg : g ∈ affineIn (Set.range b) X) :
    HasCirc g (Fintype.card ι * (t + S + 4)) := by
  classical
  obtain ⟨c, h, rfl⟩ : ∃ (c : X) (h : ι → F2 → X), g = fun ω => c + ∑ i, h i (b i ω) := by
    refine affineIn.induction hg (fun c => ⟨c, 0, by simp⟩) ?_ ?_
    · rintro _ ⟨i, rfl⟩ h
      exact ⟨0, fun k β => if k = i then h β else 0, by simp⟩
    · rintro _ _ ⟨c, h, rfl⟩ ⟨c', h', rfl⟩
      exact ⟨c + c', h + h', funext fun ω => by simp only [Pi.add_apply, Finset.sum_add_distrib]; abel⟩
  -- Each bit of a term is one of the four functions of one bit.
  have unary : HasCirc (fun (β : F2) (u : F2 → F2) => u β) 4 :=
    (HasCirc.pi_const fun u : F2 → F2 => IsProj.op (f := fun β : F2 => β) (g := fun β => β) (fun β _ => u β)
      (by fun_prop) (by fun_prop)).mono (by simp)
  have term (i : ι) : HasCirc (h i) 4 := hasCirc_bits.1 <|
    IsProj.comp_circ (g := fun (v : (F2 → F2) → F2) (j : Idx X) => v fun β => bit j (h i β)) (by fun_prop) unary
  suffices ∀ s : Finset ι, HasCirc (fun ω => c + ∑ i ∈ s, h i (b i ω)) (s.card * (t + S + 4)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using IsProj.hasCirc (f := fun _ : Ω => c) (by fun_prop)
  | insert i s hi ih =>
    refine ((add.comp₂ ((term i).comp (hb i)) ih).congr fun ω => ?_).mono ?_
    · rw [Finset.sum_insert hi, add_left_comm]
    · rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]; omega

/-- Affine functions of easily computed bits of indistinguishable inputs. -/
theorem of_indist {Ω : Type} [Bits Ω] [Fintype ι] {b : ι → Ω → F2} {t T : ℕ} {μ ν : Law Ω} {g : Ω → X}
    (h : μ ≈[T, ε] ν) (hb : ∀ i, HasCirc (b i) t) (hg : g ∈ affineIn (Set.range b) X)
    (hT : S + Fintype.card ι * (t + S + 4) ≤ T) : μ.map g ≋[S, ε] ν.map g :=
  fun _ _ _ hG _ hf => h.map (hasCirc_of_affineIn hb hG (affineIn.map hg hf)) hT

end AffIndist

/-- For `(x, y)` drawn from `μ`, the value `y` is pseudorandom given `x`. -/
def RandomGiven [Finite Y] (S : ℕ) (ε : ℝ) (μ : Law (X × Y)) : Prop := μ ≋[S, ε] (μ.map Prod.fst).prod (unif Y)

/-- A random bit string looks uniform through every affine function of its bits, with values in any group. -/
def BitsLookUniform {Ω : Type} [Bits Ω] [Finite Ω] [Nonempty Ω] (S : ℕ) (ε : ℝ) (μ : Law Ω) : Prop :=
  ∀ (X : Type) [AddCommGroup X], ∀ g ∈ affineIn (Set.range (bit (α := Ω))) X, μ.map g ≋[S, ε] law g

theorem BitsLookUniform.of_indist {Ω : Type} [Bits Ω] [Finite Ω] [Nonempty Ω] {μ : Law Ω} {T : ℕ}
    (h : μ ≈[T, ε] unif Ω) (hT : S + len Ω * (S + 4) ≤ T) : BitsLookUniform S ε μ := fun _ _ _ hg =>
  .of_indist (t := 0) h (fun i => IsProj.hasCirc fun _ => .inl ⟨i, rfl⟩) hg (by simpa [card_idx] using hT)

end LpnToLwe
