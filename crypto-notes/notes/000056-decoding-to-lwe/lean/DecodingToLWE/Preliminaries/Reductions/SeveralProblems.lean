import DecodingToLWE.Preliminaries.Reductions.OneProblem

/-! # Hybrid arguments

A hybrid argument may rest on several problems, and its loss is then a function of the advantages against all of them. Its
reductions call the algorithm once. -/

noncomputable section
namespace DecodingToLWE
open Classical
open Fintype (card)

/-- A problem together with the types of its instances and answers. -/
structure Premise : Type 1 where
  {X : Type}
  {Y : Type}
  [layoutX : Layout X]
  [layoutY : Layout Y]
  adv : (X → Law Y) → ℝ

attribute [instance] Premise.layoutX Premise.layoutY

/-- Two problems, with the indices `true` and `false`. -/
def twoProblems (P O : Premise) : Bool → Premise := fun b => cond b P O

/-- A family of problems and one more, whose index is `none`. -/
def andOneMore {I : Type} (P : I → Premise) (O : Premise) : Option I → Premise := fun o => o.elim O P

variable {B : Prims} {ι κ A X Y X' Y' : Type} [Layout A] [Layout X] [Layout Y] [Layout X'] [Layout Y'] {c d n : ℕ}

variable (B) in
/-- **The problems `P i` together reduce to `Q`.** If no reduction with one call to `D` and `c` further steps has advantage more
than `ε i` against `P i`, then `D` has advantage at most `loss ε` against `Q`. -/
def ReducesFrom (P : ι → Premise) (Q : (X → Law Y) → ℝ) (c : ℕ) (loss : (ι → ℝ) → ℝ) : Prop :=
  ∀ D ε, (∀ i (W : (X → Law Y) → (P i).X → Law (P i).Y), Calls B W 1 c → (P i).adv (W D) ≤ ε i) → Q D ≤ loss ε

namespace ReducesFrom
variable {P : ι → Premise} {Q : (X → Law Y) → ℝ} {l l' : (ι → ℝ) → ℝ} {f : ℝ → ℝ}

/-! ## Composition -/

theorem self (i : ι) : ReducesFrom B P (P i).adv 0 (· i) :=
  fun _ _ fail => fail i (fun D => D) fun _ _ _ _ _ _ program => program.le (by omega)

theorem of_reduces (i : ι) (r : Reduces B (P i).adv Q 1 c f) : ReducesFrom B P Q c fun ε => f (ε i) :=
  fun D ε fail => r D (ε i) (fail i)

theorem le (r : ReducesFrom B P Q c l) (hc : c ≤ d) (h : ∀ ε, l ε ≤ l' ε) : ReducesFrom B P Q d l' :=
  fun D ε fail => (r D ε fun i W hW => fail i W (hW.le le_rfl hc)).trans (h ε)

theorem cost (r : ReducesFrom B P Q c l) (h : c ≤ d) : ReducesFrom B P Q d l := r.le h fun _ => le_rfl

/-- Each of the problems that a reduction starts from may be reduced further. -/
theorem sub {O : κ → Premise} {loss : (κ → ℝ) → ℝ} {l : κ → (ι → ℝ) → ℝ} (r : ReducesFrom B O Q d loss)
    (h : ∀ j, ReducesFrom B P (O j).adv c (l j)) : ReducesFrom B P Q (c + d) fun ε => loss (l · ε) :=
  fun D ε fail => r D _ fun j V hV => h j (V D) ε fun i W hW => fail i (fun D => W (V D)) ((hW.comp hV).le le_rfl (by omega))

/-- One more reduction at the end. -/
theorem step {O : (X' → Law Y') → ℝ} (r : ReducesFrom B P O c l) (s : Reduces B O Q 1 d f) :
    ReducesFrom B P Q (c + d) fun ε => f (l ε) :=
  fun D ε fail => s D _ fun V hV => r (V D) ε fun i W hW => fail i (fun D => W (V D)) ((hW.comp hV).le le_rfl (by omega))

/-! ## Decision problems -/

section
variable {μ ν ρ : Law X}

theorem same (μ : Law X) : ReducesFrom B P (Decision.mk μ μ).adv c fun _ => 0 :=
  fun _ _ _ => ((congrArg _ (sub_self _)).trans abs_zero).le

theorem symm (r : ReducesFrom B P (Decision.mk μ ν).adv c l) : ReducesFrom B P (Decision.mk ν μ).adv c l :=
  fun D ε fail => (Decision.adv_symm ν μ D).trans_le (r D ε fail)

/-- The triangle inequality. -/
theorem tri (r : ReducesFrom B P (Decision.mk μ ν).adv c l) (s : ReducesFrom B P (Decision.mk ν ρ).adv c l') :
    ReducesFrom B P (Decision.mk μ ρ).adv c fun ε => l ε + l' ε :=
  fun D ε fail => (Decision.adv_triangle μ ν ρ D).trans (add_le_add (r D ε fail) (s D ε fail))

/-- An efficient map may be applied to both sides. -/
theorem laws {μ' ν' : Law Y} (r : ReducesFrom B P (Decision.mk μ ν).adv c l) (f : X → Law Y) (hf : Prog B f d)
    (h1 : μ >>= f = μ') (h0 : ν >>= f = ν') : ReducesFrom B P (Decision.mk μ' ν').adv (c + d) l :=
  r.step (Reduces.of_laws f hf h1 h0)

end

/-- **A hybrid argument** in which step `j` is an image of the problem `O j`. -/
theorem hybrid {O : Fin n → Decision Y} {H : ℕ → Law X} {f : Fin n → Y → Law X} (hf : ∀ j, Prog B (f j) c)
    (h1 : ∀ j, (O j).real >>= f j = H (j + 1)) (h0 : ∀ j, (O j).random >>= f j = H j) :
    ReducesFrom B (fun j => ⟨(O j).adv⟩) (Decision.mk (H n) (H 0)).adv c fun ε => ∑ j, ε j := fun D ε fail => by
  refine (Decision.adv_hybrid H n D).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_le_sum fun j _ =>
    (Decision.adv_of_maps (Q := ⟨H (j + 1), H j⟩) (h1 j) (h0 j) D).trans_le (fail j _ (Calls.pre (hf j)))

/-- **Parts that are independent given `a` are replaced one at a time,** and the advantages add up. -/
theorem pis {J : Type} [Fintype J] {𝒜 : Law A} {μ ν : J → A → Law Y} {l : J → (ι → ℝ) → ℝ} (hμ : ∀ j, Prog B (μ j) d)
    (hν : ∀ j, Prog B (ν j) d) (h : ∀ j, ReducesFrom B P (Decision.mk (joint 𝒜 (μ j)) (joint 𝒜 (ν j))).adv c (l j)) :
    ReducesFrom B P (Decision.mk (joint 𝒜 fun a => pi fun j => μ j a) (joint 𝒜 fun a => pi fun j => ν j a)).adv
      (c + card J * (d + 1)) fun ε => ∑ j, l j ε := by
  suffices replaced : ∀ s : Finset J, ReducesFrom B P (Decision.mk (joint 𝒜 fun a => pi fun j => if j ∈ s then μ j a else ν j a)
      (joint 𝒜 fun a => pi fun j => ν j a)).adv (c + card J * (d + 1)) fun ε => ∑ j ∈ s, l j ε by
    simpa only [Finset.mem_univ, ite_true] using replaced Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, ite_false, Finset.sum_empty] using same _
  | insert j s new ih =>
    let complete (x : A × Y) : Law (A × (J → Y)) :=
      (pi fun i => if i = j then pure x.2 else if i ∈ s then μ i x.1 else ν i x.1) >>= fun v => pure (x.1, v)
    have efficient : Prog B complete (card J * (d + 1)) :=
      Prog.bind (d := 0) (Prog.pi fun i => (Prog.iteStatic Fn.id.snd
        (Prog.iteStatic ((hμ i).call Fn.id.fst) ((hν i).call Fn.id.fst))).le (by omega)) (Fn.id.fst.fst.pair Fn.id.snd)
    have law (ρ : A → Law Y) :
        joint 𝒜 ρ >>= complete = joint 𝒜 fun a => pi fun i => if i = j then ρ a else if i ∈ s then μ i a else ν i a := by
      simp only [joint, bind_assoc, pure_bind, complete]
      exact bind_congr fun a => by rw [pi_plant _ j (ρ a), bind_assoc]
    refine (((h j).laws complete efficient ?_ ?_).tri ih).le le_rfl fun ε => (Finset.sum_insert (f := (l · ε)) new).ge
    all_goals
      rw [law]; congr 1; funext a; congr 1; funext i
      by_cases e : i = j <;> simp [e, new]

end ReducesFrom

/-- If one sample of `μ a` cannot be told from one of `ν a`, given `a`, then the same holds for many. -/
theorem Reduces.many (J : Type) [Fintype J] (𝒜 : Law A) {μ ν : A → Law Y} (hμ : Prog B μ c) (hν : Prog B ν c) :
    Reduces B (Decision.mk (joint 𝒜 μ) (joint 𝒜 ν)).adv
      (Decision.mk (joint 𝒜 fun a => iid (μ a) J) (joint 𝒜 fun a => iid (ν a) J)).adv 1 (card J * (c + 1)) (card J * ·) :=
  fun D ε fail => by
    have all := ReducesFrom.pis (J := J) (𝒜 := 𝒜) (fun _ => hμ) (fun _ => hν) fun _ =>
      ReducesFrom.self (P := fun _ : Unit => ⟨(Decision.mk (joint 𝒜 μ) (joint 𝒜 ν)).adv⟩) ()
    exact (all.cost (Nat.zero_add _).le D (fun _ => ε) fun _ => fail).trans (by simp)

end DecodingToLWE
