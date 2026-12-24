import Garbling.Separation.Implementation
import Garbling.Separation.Redrawing

/-! # Labels derived from a secret seed are as good as random labels -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Function

variable {α : Type} {F : Format} {mode : Mode} {s : Finset Query} {ι : Shape} {κ m K h : ℕ}

/-- The answers at the points of one seed. -/
def seedAnswers (κ m : ℕ) : Law (Fin m × Bool → Answer) :=
  Law.pi fun j => law (Answer.word (n := κ + (j.1.val.log2 + 1) + 1))

def labelsOf (a : Fin m × Bool → Answer) (i : Fin m) : Labels κ := (toWord _ (a (i, false)), toWord _ (a (i, true)))

/-- Fresh answers give uniform labels. -/
theorem law_labelsOf : (seedAnswers κ m).map labelsOf = unif (Fin m → Labels κ) := by
  have two (ν : Law Answer) : ν.prod ν = (Law.pi fun _ : Bool => ν).map fun x => (x false, x true) :=
    Law.eq_map_of_mass_equiv (μ := Law.pi fun _ : Bool => ν) (ν := ν.prod ν) (Equiv.boolArrowEquivProd _)
      fun x => by simp [Law.mass_pi, Law.mass_prod, mul_comm]
  have one (n : ℕ) (le : κ + 1 ≤ n) : unif (Labels κ) =
      (Law.pi fun _ : Bool => law (Answer.word (n := n))).map fun x => (toWord _ (x false), toWord _ (x true)) := by
    rw [← unif_prod_unif, ← law_toWord le, ← law_toWord (Nat.le_of_succ_le le), ← law_map Answer.word (toWord (κ + 1)),
      ← law_map Answer.word (toWord κ), Law.map_prod_map, two]
    rfl
  rw [unif_pi, funext fun i : Fin m => one (κ + (i.val.log2 + 1) + 1) (by omega), Law.pi_map,
    seedAnswers, Law.pi_uncurry]
  rfl

/-- The adversary is unlikely to hash the seed, so the labels may as well be uniform. -/
theorem forget_seed (mem : ∀ q : Query, q.length ≤ 4 * (wrap ι).u → q ∈ s) {B : Challenge ι → Table → Law α}
    (cheap : ∀ c, RandomLocal F (B c) h) (test : α → Prop) (C x) :
    Dominated F (tableOn mode s) K (fun H => (unif _).ex fun r => (B (challenge H ι C x (seedLabels H ι r)) H).pr test)
      fun H => ((unif _).ex fun p => (B (challenge H ι C x p) H).pr test) + (K + 1 + h) * (1 / 2 ^ ι.κ) := by
  let p (r : Word ι.κ) (j : Fin ι.inputs × Bool) : Query := .hash (point (List.ofFn r) j.1 j.2)
  have inj (r) : Injective (p r) := fun j j' e =>
    have := point_inj (Query.hash.inj e)
    Prod.ext (Fin.ext this.2.1) this.2.2
  have short (r j) : (p r j).length ≤ 4 * (wrap ι).u := by
    have := ι.proper
    have := Nat.log2_le_self j.1
    have := Nat.le_mul_self ι.size
    have := Nat.le_mul_of_pos_left (ι.κ + 1) ι.proper.2.1
    have : (wrap ι).u = 8 * (ι.size * ι.size) + 2 * (ι.inputs * (ι.κ + 1)) := rfl
    simp only [p, Query.length, length_point, List.length_ofFn]
    omega
  have garble (r a) (H : Table) (z) : extend (p r) a H (.garble z) = H (.garble z) :=
    extend_apply' _ _ _ fun ⟨_, e⟩ => nomatch e
  refine (Dominated.forget (μ := seedAnswers ι.κ ι.inputs) (patch := fun r => extend (p r)) (ε := 1 / 2 ^ ι.κ)
    (c := fun r H => challenge H ι C x (seedLabels H ι r)) (c' := fun a H => challenge H ι C x (labelsOf a)) cheap
    (fun _ => test) (fun r => ?_) (fun H a q => pr_word_le le_rfl fun r r' hr hr' => ?_) garble fun r a H => ?_).trans
    (.of_le fun H _ => ?_)
  · have := reversible_extend (mode := mode) (inj r) fun j => mem _ (short r j)
    rwa [funext fun j : Fin ι.inputs × Bool => (entry_hash _ (by rw [length_point, List.length_ofFn]) :
      entry mode (p r j) = law (Answer.word (n := ι.κ + (j.1.val.log2 + 1) + 1)))] at this
  · obtain ⟨j, rfl⟩ : ∃ j, p r j = q := by_contra fun no => hr (extend_apply' _ _ _ no)
    obtain ⟨j', e⟩ : ∃ j', p r' j' = p r j := by_contra fun no => hr' (extend_apply' _ _ _ no)
    exact (point_inj (Query.hash.inj e)).1.symm
  · have : seedLabels (extend (p r) a H) ι r = labelsOf a := funext fun i => by
      show (toWord _ (extend (p r) a H (p r (i, false))), toWord _ (extend (p r) a H (p r (i, true)))) = _
      rw [(inj r).extend_apply, (inj r).extend_apply]; rfl
    simp only [this, challenge, garble]
  · simp only [Law.ex_const]; rw [← law_labelsOf]; exact le_rfl

/-- The circuit `C`, with the labels `X` for the input `x`. The unused labels are `U`, after their first bits. -/
abbrev withLabels (ι : Shape) (C : Code ι) (x : Word ι.inputs) (X : Fin ι.inputs → Word (ι.κ + 1))
    (U : Fin ι.inputs → Word ι.κ) : LabeledCircuit := labeled ι C x fun i => (X i, U i)

/-- The labels that are shown are uniform whatever the input is, and independent of the unused labels. -/
theorem ex_challenge (H : Table) (C x) (φ : Challenge ι → ℝ) : ((unif _).ex fun p => φ (challenge H ι C x p)) =
    ((unif _).prod (unif _)).ex fun p => φ (toWord _ (H (.garble (withLabels ι C x p.1 p.2))), p.1) := by
  let turn (c : Bool) (p : Labels ι.κ) : Labels ι.κ := if c then (Fin.cons (!p.1 0) p.2, Fin.tail p.1) else p
  have back (c p) : turn c (turn c p) = p := by cases c <;> simp [turn]
  have same (c p) : label (turn c p) false = label p c := funext fun b => by cases c <;> cases b <;> simp [turn, label]
  let e : (Fin ι.inputs → Word (ι.κ + 1)) × (Fin ι.inputs → Word ι.κ) ≃ (Fin ι.inputs → Labels ι.κ) :=
    ⟨fun p i => turn (x i) (p.1 i, p.2 i), fun p => (fun i => (turn (x i) (p i)).1, fun i => (turn (x i) (p i)).2),
      fun p => by simp only [back], fun p => by simp only [back]⟩
  rw [unif_prod_unif, ← ex_unif_equiv e]
  refine Law.ex_congr _ fun p => congrArg φ ?_
  show challenge H ι C x (fun i => turn (x i) (p.1 i, p.2 i)) = _
  simp only [challenge, labeled, withLabels, same]
  simp [label]

end Garbling.Separation
