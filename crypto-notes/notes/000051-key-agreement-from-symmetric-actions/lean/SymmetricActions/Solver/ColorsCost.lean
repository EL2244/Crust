import SymmetricActions.Solver.Colors
import SymmetricActions.Solver.Costs
import Shared.Cryptography.Approximate.Permutations

/-! # The colors cost about `1 / γ²` calls to each test -/

noncomputable section
namespace SymmetricActions.Solver.Probes
open Equiv Finset Complexity Cryptography

variable {Q : QuantumModel} {A : Action} {α : Type} {e : α → Tree} {P : α → Probes Q A}

/-- The numbers of points, tuples and tests, and the length of an object, count as polynomial. -/
structure Sized (e : α → Tree) (P : α → Probes Q A) : Prop where
  n : PTime e fun a => (P a).n
  k : PTime e fun a => (P a).k
  tuples : PBound e fun a => ((P a).n + 1) ^ (P a).k
  tests : PTime e fun a => (P a).tests.length
  length : PTime e fun a => A.length (P a).n

theorem calls_le (P : Probes Q A) : (P.calls : ℝ) ≤ (8 * P.shifts ^ 2 * (P.n + 1 + 4 * P.shifts) + 1 : ℕ) / P.γ ^ 2 := by
  have := P.gap_pos
  have one : 1 ≤ 1 / P.γ ^ 2 := (one_le_div (by positivity)).2 (pow_le_one₀ this.le P.le_one)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [Nat.cast_succ, add_div]
  linarith

theorem one_le_div_sq (P : Probes Q A) : 1 ≤ P.S / P.γ ^ 2 :=
  (one_le_div (pow_pos P.gap_pos 2)).2 ((pow_le_one₀ P.gap_pos.le P.le_one).trans P.one_le)

namespace Sized

theorem pull {α' : Type} {e' : α' → Tree} (h : Sized e P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Sized e' fun a => P (φ a) :=
  ⟨h.n.pull φ hφ, h.k.pull φ hφ, h.tuples.pull φ hφ, h.tests.pull φ hφ, h.length.pull φ hφ⟩

theorem listed (h : Sized e P) : Listed e fun a => Fin (P a).k → Fin (P a).n :=
  .pi (.fin h.k) (.fin h.n.weaken) (h.tuples.of_le fun a => by simpa using Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem shifts (h : Sized e P) : PTime e fun a => (P a).shifts :=
  (h.tests.mulNat (.powNat h.n h.k (h.tuples.of_le fun _ => Nat.pow_le_pow_left (Nat.le_succ _) _))).succ

theorem objects (h : Sized e P) : PSpace e fun a => A.Object (P a).n := pspace_object h.length

theorem comparisons (h : Sized e P) : PSpace e fun a => (Fin (P a).k → Fin (P a).n) → (Fin (P a).k → Fin (P a).n) → Bool :=
  .arrow h.listed (.arrow h.listed (.const Bool))

/-- Fair coins give a shuffle that is close enough to uniform. -/
theorem exists_shuffle (h : Sized e P) : ∃ shuffle : ∀ a, Law (Perm (Fin (P a).n)), PSample e shuffle ∧
    ∀ a, Close ((P a).γ / (4 * (P a).shifts)) (shuffle a) (unif _) := by
  obtain ⟨shuffle, sample, close⟩ := (PApprox.unif (PUniform.perm h.n)).exists_sample
    (k := fun a => (P a).n ^ 3 + 4 * (P a).shifts) (by ptime [h.n, h.shifts])
  refine ⟨shuffle, sample, fun a => (close a).mono ?_⟩
  have := (P a).shifts_pos
  rw [pow_add, ← div_div]
  exact div_le_div₀ (P a).gap_pos.le (P a).wide (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le)

variable {shuffle : ∀ a, Law (Perm (Fin (P a).n))}

theorem costs_trial (hA : A.IsEfficient) (h : Sized e P) (sample : PSample e shuffle) (i : ∀ a, (P a).Item) :
    Costs Q e (fun a => (P a).trial (shuffle a) (i a)) fun a => (P a).S := by
  have pairs := h.objects.prod h.objects
  have perms := pspace_perm h.n
  have test : Costs Q e (fun a => (P a).tests.get (i a).1) fun a => (P a).S :=
    ⟨_, .const 1, fun a => ⟨(P a).one_le, by simpa using (P a).computes _ (List.get_mem _ _)⟩⟩
  have draw : Costs Q e (fun a (_ : A.Object (P a).n × A.Object (P a).n) => shuffle a) fun a => (P a).S := by
    obtain ⟨r, g, hr, hg, eq⟩ := sample
    obtain ⟨s, hs, circ⟩ := Easy.of_ptime (f := g) hg (.cube hr) perms
    refine .of_le (.const 0) ((PBound.const 1000).mul (((hs.add hr.pbound).add (Short.of_pspace pairs)).add (Short.of_pspace perms)))
      (fun a => (P a).one_le) fun a => (QuantumModel.Computes.of_hasRandomCirc (s := s a + r a)
        ⟨r a, Nat.le_add_left _ _, _, ((circ a).comp_proj IsProj.id.snd).mono (Nat.le_add_right _ _), fun _ => eq a⟩).mono ?_
    push_cast
    linarith
  have relabel : Easy e fun a (p : (A.Object (P a).n × A.Object (P a).n) × Perm (Fin (P a).n)) =>
      (p.1.1, p.2 • p.1.2, (p.2 : Fin (P a).n → Fin (P a).n)) :=
    .of_ptime (by ptime [hA.ptime_smul, h.n]) (pairs.prod perms)
      (h.objects.prod (h.objects.prod (.arrow (.fin h.n) (pspace_fin h.n))))
  have paint : Easy e fun a (p : A.Object (P a).n × A.Object (P a).n × (Fin (P a).n → Fin (P a).n)) =>
      (p.1, p.2.1, fun j => p.2.2 ((i a).2 j)) := .of_isProj fun _ => by fun_prop
  exact draw.bind (test.comp (paint.comp relabel)
    (.of_pspace (h.objects.prod (h.objects.prod (.arrow (.fin h.k) (pspace_fin h.n))))))
    (.of_pspace pairs) (.of_pspace perms)

theorem costs_estimate (hA : A.IsEfficient) (h : Sized e P) (sample : PSample e shuffle) (o : α → ℕ) (i : ∀ a, (P a).Item) :
    Costs Q e (fun a => (P a).estimate (shuffle a) (o a) (i a)) fun a => (P a).S / (P a).γ ^ 2 := by
  obtain ⟨t, ht, le⟩ : ∃ t, PBound e t ∧ ∀ a, ((P a).calls : ℝ) ≤ t a / (P a).γ ^ 2 :=
    ⟨fun a => 8 * (P a).shifts ^ 2 * ((P a).n + 1 + 4 * (P a).shifts) + 1, by ptime [h.n, h.shifts], fun a => (P a).calls_le⟩
  refine ((h.costs_trial hA sample i).count (β := fun a => t a + (P a).n ^ 3 * 2) (fun a c => (P a).round (o a) (c / (P a).calls))
    (fun a => (P a).calls_pos) (ht.add ((h.n.pbound.pow 3).mul (.const 2))) (fun a => ?_)
    (.of_pspace (h.objects.prod h.objects)) (.of_pspace (.cube (by ptime [h.n])))).absorb ht
    (fun a => (P a).one_le_div_sq) fun a => ?_
  · have few : (t a : ℝ) ≤ 2 ^ t a := by exact_mod_cast Nat.lt_two_pow_self.le
    have := (le a).trans (div_le_div₀ (by positivity) few (by positivity) (pow_le_pow_left₀ (by positivity) (P a).wide 2))
    rw [one_div, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_add] at this
    exact_mod_cast this
  · exact (mul_le_mul_of_nonneg_right (le a) (zero_le_one.trans (P a).one_le)).trans_eq (by ring)

theorem costs_compare (hA : A.IsEfficient) (h : Sized e P) (sample : PSample e shuffle) (o : α → ℕ) :
    Costs Q e (fun a => (P a).compare (shuffle a) (o a)) fun a => (P a).S / (P a).γ ^ 2 := by
  have pairs := h.objects.prod h.objects
  have items : Listed e fun a => Bool × (P a).Item := (Listed.const Bool).prod ((Listed.fin h.tests).prod h.listed)
  have colors : PSpace e fun a => Str ((P a).n ^ 3 + 1) := .cube (by ptime [h.n])
  have h' := h.pull (Sigma.fst (β := fun a => Bool × (P a).Item)) .self
  have one := (h'.costs_estimate hA (sample.pull Sigma.fst .self) (fun p => o p.1) fun p => p.2.2).comp
    (g := fun (p : Σ a, Bool × (P a).Item) (q : A.Object (P p.1).n × A.Object (P p.1).n) =>
      (q.1, if p.2.1 = true then q.2 else q.1))
    (.of_isProj fun _ => IsProj.id.fst.prodMk (.ite _ IsProj.id.snd IsProj.id.fst)) (.of_pspace (h'.objects.prod h'.objects))
  have all := Costs.pi (R := fun a => (P a).S / (P a).γ ^ 2)
    (f := fun a (i : Bool × (P a).Item) (q : A.Object (P a).n × A.Object (P a).n) =>
      (P a).estimate (shuffle a) (o a) i.2 (q.1, if i.1 = true then q.2 else q.1))
    one (fun a => (P a).one_le_div_sq) (PTime.fintypeCard items).pbound (.of_pspace pairs) (.of_pspace colors)
  exact all.map (g := fun a (p : (A.Object (P a).n × A.Object (P a).n) × (Bool × (P a).Item → Str ((P a).n ^ 3 + 1))) u v =>
      decide (∀ t, p.2 (true, t, v) = p.2 (false, t, u)))
    (.of_ptime (by ptime [h.listed, h.tests]) (pairs.prod (.arrow items colors)) h.comparisons)
    (.of_pspace pairs) (.of_pspace (.arrow items colors)) (.of_pspace h.comparisons)

end Sized
end SymmetricActions.Solver.Probes
