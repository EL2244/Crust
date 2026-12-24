import Proof.Program.Entries
import Proof.Program.Derive
/-! # The entries for DERIVE -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} [Admissible E] {B : Build} {F : Calls} {wide : ℕ}
  {w : Which} {more : List Named}

theorem derive_entries (R : Ready B F E wide w more) (v u : Vector Byte (2 * B.L)) :
    (∀ f ∈ ["derive_a_projective", "derive_a_serial_projective", "derive_b_projective"],
      B.Triple (B.own F f (words v.toList)) 0 (DERIVE E B.L v)) ∧
    (∀ f ∈ ["derive_a_affine", "derive_a_serial_affine", "derive_b_affine", "derive_c_affine", "derive_ac_affine",
        "derive_c_gcd_affine"], B.Affine (B.own F f (words v.toList)) 0 (affine (DERIVE E B.L v))) ∧
    (let y := B.own F "derive_d_x_only" (words v.toList)
     B.Is 8 (B.at y 0) (formD E (mix (halves B.L v))).1 ∧ B.Is 8 (B.at y 1) (formD E (mix (halves B.L v))).2) ∧
    (let y := B.own F "derive_b_x2_projective" (words (v.toList ++ u.toList))
     B.Triple y 0 (DERIVE E B.L v) ∧ B.Triple y 1 (DERIVE E B.L u)) ∧
    (let y := B.own F "derive_b_x2_affine" (words (v.toList ++ u.toList))
     B.Affine y 0 (affine (DERIVE E B.L v)) ∧ B.Affine y 1 (affine (DERIVE E B.L u))) := by
  have f := Claim.forms E (mix (halves B.L v))
  obtain ⟨a, b, -, e, run⟩ := R.two v
  obtain ⟨a', b', c', d', e', e'', run'⟩ := R.four v u
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, DERIVE]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine point1 (run (key := .derive_a_projective) (by listed)) fun _ _ _ h => ?_
    prog R.S.common h [derive_a, put_point]
    rw [h5, h2, e, f.1]
  · refine point1 (run (key := .derive_a_serial_projective) (by listed)) fun _ _ _ h => ?_
    prog R.S.common h [derive_a_serial, put_point]
    rw [h5, h2, e, f.1]
  · refine point1 (run (key := .derive_b_projective) (by listed)) fun _ _ _ h => ?_
    prog R.S.common h [derive_b, put_point]
    rw [h5, h2, e]
  · refine affine1 (run (key := .derive_a_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_a, point_to_affine, put_affine]
    rwa [h5, h2, e, f.1] at h7
  · refine affine1 (run (key := .derive_a_serial_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_a_serial, point_to_affine, put_affine]
    rwa [h5, h2, e, f.1] at h7
  · refine affine1 (run (key := .derive_b_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_b, point_to_affine, put_affine]
    rwa [h5, h2, e] at h7
  · refine affine1 (run (key := .derive_c_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_c, put_affine]
    rwa [h2, e, ← Option.getD_some (b := (0, 0)) (a := formC E _), ← f.2.1] at h4
  · refine affine1 (run (key := .derive_ac_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_ac, put_affine]
    rwa [h2, e, ← Option.getD_some (b := (0, 0)) (a := formC E _), ← f.2.1] at h4
  · refine affine1 (run (key := .derive_c_gcd_affine) (by listed)) fun _ _ h => ?_
    prog R.S.common h [derive_c_gcd, put_affine]
    rwa [h2, e, f.2.2.1, ← Option.getD_some (b := (0, 0)) (a := formC E _), ← f.2.1] at h4
  · obtain ⟨m, h⟩ := run (f := "derive_d_x_only") (key := .derive_d_x_only) (outs := [.fe, .fe]) (by listed)
    have c : ∀ x z, R.S.D .derive_d_x_only [a, b] [x, z] → (x.f, z.f) = formD E (mix (halves B.L v)) := fun _ _ h => by
      prog R.S.common h [derive_d, R.S.prims]
      rw [h4, h5, h2, e]
    rw [← c _ _ h]
    simp only [Build.Is, Build.at, Nat.zero_mul, Nat.one_mul]
    exact ⟨⟨m.1, rfl⟩, by simpa [fmt, Fmt.width, Fmt.holds] using m.2.1, by simp [fmt, Fmt.width, Fmt.view, Val.fe]⟩
  · obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := point2 (Φ := (· = formB E (mix (halves B.L v)))) (Ψ := (· = formB E (mix (halves B.L u))))
      (run' (f := "derive_b_x2_projective") (key := .derive_b_x2_projective) (by listed)) fun _ _ _ _ _ _ h => by
        prog R.S.common h [derive_b_x2, put_point]
        rw [h10, h13, h4.1, h4.2, e', e'']
        exact ⟨rfl, rfl⟩
    exact ⟨a, b⟩
  · refine affine2 (run' (key := .derive_b_x2_affine) (by listed)) fun _ _ _ _ h => ?_
    prog R.S.common h [derive_b_x2, point_to_affine2, put_affine]
    rw [h10.1, h4.1, e'] at h14
    rw [h10.2, h4.2, e''] at h16
    exact ⟨h14, h16⟩

end HashToGroup.Program
