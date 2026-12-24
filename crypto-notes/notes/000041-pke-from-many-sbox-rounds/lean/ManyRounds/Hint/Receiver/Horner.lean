import ManyRounds.Cipher.Field
import ManyRounds.Hint.Receiver.Reachability

/-! # Naming field elements from equations between them

Suppose that we have a list of unknown elements that includes the whole field. We can tell when one of them is 0, when
one is another plus a known t, and when one is another times ϑ. If ϑ lies in no proper subfield, then every element is t
times a polynomial in ϑ. So by Horner's rule the two steps lead from 0 to every element, and we learn all the values.

This is where the proof uses the property (Cross-ratio). -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {B c e e' u : ℕ} {Ω α ι : Type} [Bits α] [IsBase B] {K : BinaryField u} {ϑ : K}

open IntermediateField in
theorem exists_polynomial (generates : ∀ F : Subfield K, ϑ ∈ F → F = ⊤) [Algebra F2 K] (v : K) :
    ∃ p : Polynomial F2, p.aeval ϑ = v := by
  have mem : v ∈ F2⟮ϑ⟯.toSubalgebra := (generates F2⟮ϑ⟯.toSubfield (mem_adjoin_simple_self F2 ϑ)).ge (Subfield.mem_top v)
  rwa [adjoin_simple_toSubalgebra_of_isAlgebraic (.of_finite F2 ϑ), Algebra.adjoin_singleton_eq_range_aeval] at mem

/-- Horner's rule. -/
theorem horner_induction (generates : ∀ F : Subfield K, ϑ ∈ F → F = ⊤) {G : K → Prop} (zero : G 0)
    (add_one : ∀ v, G v → G (v + 1)) (mul : ∀ v, G v → G (ϑ * v)) (v : K) : G v := by
  let := ZMod.algebra K 2
  obtain ⟨p, rfl⟩ := exists_polynomial generates v
  induction p using Polynomial.recOnHorner with
  | M0 => simpa using zero
  | MC p a _ nonzero ih => simpa [(F2.eq_zero_or_one a).resolve_left nonzero] using add_one _ ih
  | MX p _ ih => simpa [mul_comm] using mul _ ih

theorem Observer.Decides.of_horner {O : Observer B Ω α} [IsSmall B ι e] [IsSmall B K e'] {f : Ω → ι → K} {t : Ω → K}
    (generates : ∀ F : Subfield K, ϑ ∈ F → F = ⊤) (onto : ∀ ω, O.good ω → Surjective (f ω)) (unit : ∀ ω, O.good ω → t ω ≠ 0)
    (known : ∀ v, O.Decides c fun ω => t ω = v) (zero : ∀ a, O.Decides c fun ω => f ω a = 0)
    (add : ∀ a b, O.Decides c fun ω => f ω b = f ω a + t ω) (mul : ∀ a b, O.Decides c fun ω => f ω b = ϑ * f ω a)
    (a : ι) (v : K) : O.Decides (c + 4 * (e + e') + 40) fun ω => f ω a = v := by
  -- The vertex (a, v) stands for the claim that f a = v t. The true claims are those that a path joins to a zero of f.
  let edge (p q : ι × K) (ω : Ω) : Prop :=
    (f ω q.1 = f ω p.1 + t ω ∧ q.2 = p.2 + 1) ∨ (f ω q.1 = ϑ * f ω p.1 ∧ q.2 = ϑ * p.2)
  let Reached (p : ι × K) (ω : Ω) : Prop := ∃ s, f ω s = 0 ∧ Relation.ReflTransGen (edge · · ω) (s, 0) p
  have edges (p q : ι × K) : O.Decides (c + 4) (edge p q) :=
    (((add p.1 q.1).and (const O (q.2 = p.2 + 1))).or ((mul p.1 q.1).and (const O (q.2 = ϑ * p.2)))).mono
  have sound (ω : Ω) (p : ι × K) : Reached p ω → f ω p.1 = p.2 * t ω := by
    rintro ⟨s, start, path⟩
    induction path with
    | refl => rw [start, zero_mul]
    | tail _ h ih => rcases h with h | h <;> rw [h.1, h.2, ih] <;> ring
  have complete (ω : Ω) (good : O.good ω) : ∀ v a, f ω a = v * t ω → Reached (a, v) ω := by
    refine horner_induction generates (fun a h => ⟨a, h.trans (zero_mul _), .refl⟩) ?_ ?_ <;>
      intro v ih a h <;> obtain ⟨b, hb⟩ := onto ω good (v * t ω) <;> obtain ⟨s, start, path⟩ := ih b hb
    · exact ⟨s, start, path.tail (Or.inl ⟨by show f ω a = f ω b + t ω; rw [h, hb]; ring, rfl⟩)⟩
    · exact ⟨s, start, path.tail (Or.inr ⟨by show f ω a = ϑ * f ω b; rw [h, hb]; ring, rfl⟩)⟩
  refine (cases known fun t => any fun s => (zero s).and (reachable edges (s, 0) (a, v / t))).of_iff fun ω good => ?_
  have cancel : v / t ω * t ω = v := div_mul_cancel₀ v (unit ω good)
  exact ⟨fun h => (sound ω _ h).trans cancel, fun h => complete ω good _ a (h.trans cancel.symm)⟩

end ManyRounds
