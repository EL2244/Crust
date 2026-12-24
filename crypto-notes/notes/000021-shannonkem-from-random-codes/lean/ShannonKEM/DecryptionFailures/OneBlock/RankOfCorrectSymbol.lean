import ShannonKEM.DecryptionFailures.OneBlock.SumsOverDistances
/-! This file bounds the probability that, in one inner block, the weight of the noise, clipped to a
window, equals `d`, the correct symbol has rank at least `r + 1`, and the reliability of the block
exceeds `s - j`. The main result, `place_ok`, shows that entry `j` of the vector computed by `place`
from valid packed bounds is an upper bound on this probability times a fixed scale factor, for every
`j ≤ s`. Entry `s + 1` gives such a bound without the condition on the reliability. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw ShannonKEM.Tables.Metrics
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {G b h u l lo clip d s r ρ c : ℕ} {w : Ω → ℕ} {σ : Fin G → Num h u → Symbol b} {f : Symbol 32 → Symbol h → Symbol h} {v : Win} {x : Line} {k : Packed}
attribute [local irreducible] avg symbolRank reliability
/-- A bound over the tie-breaking value by two counts gives a bound over the whole block by their
means. -/
theorem both {E : BlockInput Ω G b l h → Prop} (C : Cols Ω G b l → Prop) (hC : ∀ ζ, v.cl (wt l w ζ) = d ↔ C ζ) (H H' : Cols Ω G b l → ℚ) (e : ∀ ζ g, v.cl (wt l w ζ) = d → (Pr fun p => E (ζ.1, ζ.2, p, g)) * c ≤ H ζ + H' ζ) :
    c * (At w v d E * 2 ^ v.S) ≤ ((avg fun ζ => ind (C ζ) * H ζ) + avg fun ζ => ind (C ζ) * H' ζ) * 2 ^ v.S := by
  have t := lift (E := E) (κ := c) _ (fun ζ => H ζ + H' ζ) fun ζ q => by rw [← avg_mul']; exact avg_le_const fun g => e ζ g q
  rw [← At] at t
  simp only [hC, Rat.mul_add, avg_add] at t
  rw [← Rat.mul_assoc, Rat.mul_comm c]
  exact Rat.mul_le_mul_of_nonneg_right t (two0 _)
omit [Fintype Ω] [Nonempty Ω] in
theorem more {X : ℚ} {t : ℕ} (ρ : ℕ) (e : c * X ≤ t) : (c * ρ : ℕ) * X ≤ (ρ * t : ℕ) := by
  rw [Nat.mul_comm, Rat.natCast_mul, Rat.natCast_mul, Rat.mul_assoc]; exact mul_le_mul_of_nonneg_left e Rat.natCast_nonneg
/-- An event that makes a count positive has probability at most that count. -/
theorem once {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (e : ∀ a, E a → 1 ≤ c) : Pr E ≤ c := avg_le_const fun a =>
  if q : E a then (ind_pos q).symm ▸ Rat.natCast_le_natCast.2 (e a q) else (ind_neg q).symm ▸ Rat.natCast_nonneg
/-- For one noise weight `d`, the entries of `place` bound the probabilities of a high rank together
with a high reliability. Each entry comes from the mass, the first moment or the second. -/
theorem place_ok (m : Mds σ) (t : Mult f) (hb : k.b = v.B) (b0 : 0 < k.b) (hk : k.m * (k.l + 1) = s + 2) (ok : lo ≤ v.d0 ∧ s ≤ v.d1 ∧ v.d1 ≤ clip) (o : x.Ok l w σ v d) :
    Ov k.b (place k v s r ρ d x) (fun j => (2 * (r + 1) * ρ : ℕ) * (At w v d (fun ξ : BlockInput Ω G b l h => r + 1 ≤ symbolRank (sc lo clip w σ f ξ) ξ.2.2.1 0 ∧ (j ≤ s → s - j < reliability s (sc lo clip w σ f ξ))) * 2 ^ v.S)) (· < s + 2) := by
  obtain ⟨A, P, hA, hP, a, p⟩ := o.2
  rw [← hb] at hA hP
  have sf (ξ : BlockInput Ω G b l h) (q : v.cl (wt l w (ξ.1, ξ.2.1)) = d) : sc lo clip w σ f ξ 0 ≤ d ∨ v.d1 ≤ d := by have := self (lo := lo) (clip := clip) (w := w) m t ξ; unfold Win.cl at q; omega
  have st (ξ : BlockInput Ω G b l h) (q) {g} (z : r + 1 ≤ symbolRank (sc lo clip w σ f ξ) ξ.2.2.1 0) := strong (s0 := s) (g := g) ((sf ξ q).imp_right (Nat.le_trans ok.2.1)) (Nat.le_trans (Nat.le_add_left ..) z)
  unfold place
  generalize e : (x.two && _ && _ && _) = two
  have tw (q : two = true) : x.two = true ∧ r = ρ ∧ v.d0 < d ∧ d < v.d1 := by simpa only [← e, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc] using q
  have hC (q : v.d0 < d ∧ d < v.d1) (ζ : Cols Ω G b l) : v.cl (wt l w ζ) = d ↔ wt l w ζ = d := by unfold Win.cl; omega
  refine .pick ?_ ?_
  · let F (y : ℕ) : ℚ := (2 * ρ : ℕ) * (At w v d (fun ξ : BlockInput Ω G b l h => r + 1 ≤ symbolRank (sc lo clip w σ f ξ) ξ.2.2.1 0 ∧ min d s - y < reliability s (sc lo clip w σ f ξ)) * 2 ^ v.S)
    have nr {y} (q : y ≤ min d s) (ζ : Cols Ω G b l) (g) (c : v.cl (wt l w ζ) = d) (p)
        (z : r + 1 ≤ symbolRank (sc lo clip w σ f (ζ.1, ζ.2, 0, g)) p 0 ∧ min d s - y < reliability s (sc lo clip w σ f (ζ.1, ζ.2, 0, g))) : 1 ≤ cn (near (sc lo clip w σ f (ζ.1, ζ.2, 0, g)) y) := by
      have := (st (ζ.1, ζ.2, p, g) c z.1 z.2).2; rwa [show min d s - (min d s - y) = y by omega] at this
    have a1 {R : ℕ → Prop} (z : ∀ y, R y → y ≤ min d s) : Ov k.b (x.a.mul (2 * ρ)) F R := ⟨_, hA.mul _, fun y q => scale (Rat.le_trans (le_of_eq (Rat.mul_one _).symm) (lift _ _ fun ζ c =>
      (Rat.mul_one _).symm ▸ avg_le_const fun g => Rat.le_trans (once (nr (z y q) ζ g c)) (near_le t g (by have := z y q; omega)))) (a y (by have := z y q; omega))⟩
    obtain ⟨z, hz, q⟩ : Ov k.b (cond two (pick k (s + 1) (x.a.mul (2 * ρ)) x.p) (x.a.mul (2 * ρ))) F (· ≤ min d s) := by
      cases two
      · exact a1 fun _ => id
      obtain ⟨t1, rfl, t2⟩ := tw rfl
      refine .pick (a1 fun _ => And.left) ⟨_, hP, fun y q => Rat.le_trans (both _ (hC t2) _ _ fun ζ g c => ?_) ((p t1 t2.1 t2.2).2 y (by omega))⟩
      have := joint2 ((sf (ζ.1, ζ.2, 0, g) c).resolve_right (by omega)) (fun _ => And.left) (nr q ζ g c)
      rw [Nat.one_mul] at this
      exact Rat.le_trans this (add_le_add (duo_le t g (by omega) (by omega)) (duo_le t g (by omega) (by omega)))
    refine ⟨_, (hz.mul _).shl _, fun j o => ?_⟩
    (try dsimp only); split
    · exact never fun ξ c z => by have := (st ξ c z.1 (z.2 (by omega))).1; omega
    · have := more (r + 1) (q (j - (s - d)) (by omega))
      rw [show min d s - (j - (s - d)) = s - j by omega, Nat.mul_right_comm] at this
      simpa only [show j ≤ s by omega, true_imp_iff] using this
  · let F (_ : ℕ) : ℚ := (2 * (r + 1) * ρ : ℕ) * (At w v d (fun ξ : BlockInput Ω G b l h => r + 1 ≤ symbolRank (sc lo clip w σ f ξ) ξ.2.2.1 0) * 2 ^ v.S)
    have a1 : Ov k.b (pick k (v.d1 - d - (v.d1 - d - 1)) (((x.a.shr (k.b * d)).add (x.a.shr (k.b * (d + 1)))).mul ρ) (k.one.mul (2 * (r + 1) * ρ * x.f))) F (· = 0) := by
      refine .pick ⟨_, ((hA.shr d).add (hA.shr _)).mul ρ, ?_⟩ (.flat b0 fun i z => ⟨by omega, mass o _⟩)
      rintro _ ⟨rfl, q⟩
      refine more ρ (Rat.le_trans (both _ (fun _ => Iff.rfl) _ _ fun ζ g c => Rat.le_trans (many ((sf (ζ.1, ζ.2, 0, g) c).resolve_right (by omega)) fun _ => id)
        (add_le_add (near_le t g (by omega)) (near_le t g (by omega)))) ?_)
      rw [Rat.add_mul, Rat.natCast_add]; exact add_le_add (a _ (by omega)) (a _ (by omega))
    generalize pick k _ _ _ = τ at a1 ⊢
    obtain ⟨z, hz, q⟩ : Ov k.b (cond two (pick k 1 (k.one.mul x.q) τ) τ) F (· = 0) := by
      cases two
      · exact a1
      obtain ⟨t1, rfl, t2⟩ := tw rfl
      refine .pick (.flat b0 fun i z => ⟨by omega, Rat.le_trans (both _ (hC t2) _ _ fun ζ g c => ?_) (p t1 t2.1 t2.2).1⟩) a1
      rw [Nat.mul_assoc]
      exact Rat.le_trans (many2 ((sf (ζ.1, ζ.2, 0, g) c).resolve_right (by omega)) fun _ => id) (add_le_add (duo_le t g (by omega) (by omega)) (duo_le t g (by omega) (by omega)))
    refine ⟨_, hz.conv (.one b0) 1, fun j o => ?_⟩
    rw [show cv z _ 1 j = z 0 by show 0 + z 0 * un _ j = _; rw [un, ite_eq_left (by omega), Nat.mul_one, Nat.zero_add]]
    exact Rat.le_trans (mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (avg_le fun _ => ind_le (And.imp_right And.left)) (two0 _)) Rat.natCast_nonneg) (q 0 rfl)
end ShannonKEM.Slots.InnerBlock
