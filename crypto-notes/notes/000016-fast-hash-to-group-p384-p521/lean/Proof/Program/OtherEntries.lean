import Proof.Program.Entries
import Proof.Program.FourthRootAffine
import Proof.Program.Rfc9380Chord
import Proof.Program.Rfc9380Forward
import Proof.Program.Total
import Proof.Program.TwoSymbols
import Proof.Program.Swift
import Proof.Program.SixthRoot
/-! # The entries for the other maps, and the powers -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Baseline Isa
open Rfc8017 (OS2IP)
open Rfc9380 (IsSqrt)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {B : Build} {F : Calls} {wide : ℕ}
  {w : Which} {more : List Named} (R : Ready B F E wide w more)
include R

theorem power_entries :
    ∀ e ∈ [("p1d4", (p + 1) / 4), ("m3d4", (p - 3) / 4), ("p1d8", (p + 1) / 8), ("m7d8", (p - 7) / 8)], ∀ x, B.mag 8 (B.at x 0) →
      B.Is 1 (B.at (B.own F ("pow_" ++ e.1) x) 0) (B.fe p (B.at x 0) ^ e.2) ∧
      (B.mag 8 (B.at x 1) → ∀ i < 2, B.Is 1 (B.at (B.own F ("pow2_" ++ e.1) x) i) (B.fe p (B.at x i) ^ e.2)) := by
  have one : ∀ {f k e}, (f, k, [.fe], [.fe]) ∈ powers → (∀ {a r}, R.S.D k [a] [r] → r.f = a.f ^ e) → ∀ x, B.mag 8 (B.at x 0) →
      B.Is 1 (B.at (B.own F f x) 0) (B.fe p (B.at x 0) ^ e) := fun m c x h => by
    simp only [Build.at, Nat.zero_mul] at h ⊢
    exact (R.powers _ m x ⟨h, trivial⟩).imp (·.1) c
  have two : ∀ {f k e}, (f, k, [.fe, .fe], [.fe, .fe]) ∈ powers →
      (∀ {a b r s}, R.S.D k [a, b] [r, s] → r.f = a.f ^ e ∧ s.f = b.f ^ e) → ∀ x, B.mag 8 (B.at x 0) → B.mag 8 (B.at x 1) →
      ∀ i < 2, B.Is 1 (B.at (B.own F f x) i) (B.fe p (B.at x i) ^ e) := fun m c x h h' i hi => by
    simp only [Build.at, Nat.zero_mul, Nat.one_mul] at h h'
    obtain ⟨a, d⟩ := R.powers _ m x ⟨h, by simpa [fmt, Fmt.holds, Fmt.width] using h', trivial⟩
    have := c d
    simp only [fmt, Fmt.Holds, Fmt.holds, Fmt.width, Fmt.view, Val.fe, List.map, Nat.zero_add] at a this
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [Build.at, Build.Is] using And.intro a.1 this.1
    · simpa [Build.at, Build.Is] using And.intro a.2.1 this.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun x h => ⟨one (by decide +kernel) pow_p1d4 x h, two (by decide +kernel) pow2_p1d4 x h⟩,
    fun x h => ⟨one (by decide +kernel) pow_m3d4 x h, two (by decide +kernel) pow2_m3d4 x h⟩,
    fun x h => ⟨one (by decide +kernel) pow_p1d8 x h, two (by decide +kernel) pow2_p1d8 x h⟩,
    fun x h => ⟨one (by decide +kernel) pow_m7d8 x h, two (by decide +kernel) pow2_m7d8 x h⟩⟩

variable [Admissible E]

theorem fourth_root_entries (hp : p % 16 = 15) (C : FA E w R.S.κ) (v u : Vector Byte (2 * B.L)) :
    (∀ f ∈ ["fourth_root_written", "fourth_root_shared", "fourth_root_forward"],
      B.Map F f v.toList 0 (affine (FourthRoot.DERIVE E B.L v))) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 0 (affine (FourthRoot.DERIVE E B.L v)) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 1 (affine (FourthRoot.DERIVE E B.L u)) ∧
    B.Affine (B.run F "fourth_root_inverse_in_power_affine" v.toList) 0 (FourthRoot.ALMOST E (halves B.L v)) := by
  obtain ⟨a, b, -, e, G⟩ := R.two v
  obtain ⟨a', b', c', d', e', e'', G'⟩ := R.four v u
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, FourthRoot.DERIVE]
  have pr := point2 (G' (f := "fourth_root_forward_x2_projective") (key := .fourth_root_forward_x2_projective) (by listed))
    (Φ := (Stands · (affine (FourthRoot.MAP E (halves B.L v))))) (Ψ := (Stands · (affine (FourthRoot.MAP E (halves B.L u)))))
    fun _ _ _ _ _ _ h => by
      prog R.S.common h [fourth_root_forward_x2 hp C.toFR, put_point]
      rwa [h10, h13, ← e', ← e'']
  have af := affine2 (G' (f := "fourth_root_forward_x2_affine") (key := .fourth_root_forward_x2_affine) (by listed))
    (P := affine (FourthRoot.MAP E (halves B.L v))) (P' := affine (FourthRoot.MAP E (halves B.L u))) fun _ _ _ _ h => by
      prog R.S.common h [fourth_root_forward_x2 hp C.toFR, point_to_affine2, put_affine]
      rw [h10.1, Stands.affine h4.1, e'] at h14
      rw [h10.2, Stands.affine h4.2, e''] at h16
      exact ⟨h14, h16⟩
  rw [← e]
  exact ⟨⟨R.map (kp := .fourth_root_written_projective) (ka := .fourth_root_written_affine) R.S.common G
      (fun h => fourth_root_written C.toFR h ▸ FourthRoot.stands_MAP hp _) 2 rfl rfl (by listed) (by listed),
    R.map (kp := .fourth_root_shared_projective) (ka := .fourth_root_shared_affine) R.S.common G
      (fun h => fourth_root_shared C.toFR h ▸ FourthRoot.stands_MAP hp _) 2 rfl rfl (by listed) (by listed),
    R.map (kp := .fourth_root_forward_projective) (ka := .fourth_root_forward_affine) R.S.common G
      (fourth_root_forward hp C.toFR) 2 rfl rfl (by listed) (by listed)⟩, e ▸ ⟨pr.1, af.1⟩, ⟨pr.2, af.2⟩,
    R.direct (ka := .fourth_root_inverse_in_power_affine) R.S.common G (fourth_root_inverse_in_power hp C) 2 rfl (by listed)⟩

section
variable {Z : GF p} {sqrt : GF p → GF p} (C : Swu E w R.S.κ Z) (s : IsSqrt sqrt)
include C s

theorem hash_entries (v : Vector Byte (2 * wide)) :
    let u0 := GF.ofNat p (OS2IP (v.toList.take wide))
    let u1 := GF.ofNat p (OS2IP (v.toList.drop wide))
    B.Map F "sswu_hash" v.toList 0 (sswuTwice E sqrt Z u0 u1) ∧ B.Map F "sswu_hash_serial" v.toList 0 (sswuTwice E sqrt Z u0 u1) ∧
      B.Affine (B.run F "sswu_hash_forward_affine" v.toList) 0 (sswuTwice E sqrt Z u0 u1) ∧
      B.Affine (B.run F "sswu_hash_inverse_in_power_affine" v.toList) 0 (sswuTwiceAlmost E sqrt Z u0 u1) := by
  obtain ⟨a, b, ha, hb, G⟩ := run2 R.calls (.inr rfl) v.toList (by simp; rfl)
  rw [show v.toList.take wide = a.b from ha.symm, show v.toList.drop wide = b.b from hb.symm]
  exact ⟨R.map (kp := .sswu_hash_projective) (ka := .sswu_hash_affine) R.S.common G (fun h => (sswu_hash C s h).1) 2 rfl rfl
      (by listed) (by listed),
    R.map (kp := .sswu_hash_serial_projective) (ka := .sswu_hash_serial_affine) R.S.common G
      (fun h => (sswu_hash_serial C s h).1) 2 rfl rfl (by listed) (by listed),
    R.direct (ka := .sswu_hash_forward_affine) R.S.common G (sswu_hash_forward C s) 2 rfl (by listed),
    R.direct (ka := .sswu_hash_inverse_in_power_affine) R.S.common G (sswu_hash_inverse_in_power C s) 2 rfl (by listed)⟩

theorem encode_entries (v : Vector Byte wide) :
    B.Map F "sswu_encode" v.toList 0 (sswu E sqrt Z (.ofNat p (OS2IP v.toList))) ∧
      B.Affine (B.run F "sswu_encode_inverse_in_power_affine" v.toList) 0 (sswu E sqrt Z (.ofNat p (OS2IP v.toList))) := by
  obtain ⟨a, ha, G⟩ := run1 R.calls (.inr rfl) v.toList (by simp; rfl)
  have := And.intro (R.map (f := "sswu_encode") (kp := .sswu_encode_projective) (ka := .sswu_encode_affine) R.S.common G
      (fun h => (sswu_encode C s h).1) 1 rfl rfl (by listed) (by listed))
    (R.direct (f := "sswu_encode_inverse_in_power_affine") (ka := .sswu_encode_inverse_in_power_affine) (P := sswu E sqrt Z (Program.wide a))
      R.S.common G (fun h => by rw [sswu_encode_inverse_in_power C s h]; rfl) 1 rfl (by listed))
  rwa [Program.wide, ha] at this
end

theorem other_entries (t : Vector Byte B.L) (v : Vector Byte (2 * B.L)) :
    let h := halves (p := p) B.L v
    B.Map F "total_branch" t.toList 0 (affine (TOTAL E (half t.toList))) ∧
    B.Map F "total_twice" v.toList 0 (totalTwice E h.1 h.2) ∧ B.Map F "total_twice_serial" v.toList 0 (totalTwice E h.1 h.2) ∧
    B.Map F "two_symbols" v.toList 0 (twoSymbols E h.1 h.2) ∧ E.OnCurve (twoSymbols E h.1 h.2) := by
  obtain ⟨c, hc, G'⟩ := run1 R.calls (.inl rfl) t.toList (by simp; rfl)
  obtain ⟨a, b, -, e, G⟩ := R.two v
  rw [← e]
  refine ⟨R.map (kp := .total_branch_projective) (ka := .total_branch_affine) R.S.common G'
      (fun h => total_branch h ▸ hc ▸ (total_lands _).1) 1 rfl rfl (by listed) (by listed),
    R.map (kp := .total_twice_projective) (ka := .total_twice_affine) R.S.common G (fun h => (total_twice h).1) 2 rfl rfl
      (by listed) (by listed),
    R.map (kp := .total_twice_serial_projective) (ka := .total_twice_serial_affine) R.S.common G
      (fun h => (total_twice_serial h).1) 2 rfl rfl (by listed) (by listed),
    R.map (kp := .two_symbols_projective) (ka := .two_symbols_affine) R.S.common G (fun h => (two_symbols h).1) 2 rfl rfl
      (by listed) (by listed), ?_⟩
  have h := (G (f := "two_symbols_projective") (key := .two_symbols_projective) (outs := [.fe, .fe, .fe]) (by listed)).2
  obtain ⟨ρ, hρ, -, h', -⟩ := R.S.common.at h rfl
  obtain ⟨rfl, rfl, -⟩ := by simpa only [Gen.two_symbols_projective, regs, List.cons.injEq] using hρ
  exact (two_symbols h').2

theorem swift_entries (l : 0 < B.L) (U : Unfolds R.S.D R.S.κ Gen.own521) (V : (swift R.S.κ).Valid E ∧ R.S.κ .SW_A4 = 4 * R.S.κ .SW_A)
    (v : Vector Byte (2 * B.L)) (m : more = named521 := by rfl) :
    let P := Baseline.swiftec (swift R.S.κ) (halves B.L v).1 (halves B.L v).2 (v.toList.headD 0).msb
    B.Map F "swiftec" v.toList 0 P ∧ E.OnCurve P := by
  subst m
  obtain ⟨a, b, ha, e, G⟩ := R.two v
  rw [← e, show v.toList.headD 0 = a.b.headD 0 by rw [ha]; cases v.toList <;> cases h : B.L <;> simp_all]
  refine ⟨R.map (kp := .swiftec_projective) (ka := .swiftec_affine) U G (fun h => (swiftec U V h).1) 2 rfl rfl
    (by listed) (by listed), ?_⟩
  have h := (G (f := "swiftec_projective") (key := .swiftec_projective) (outs := [.fe, .fe, .fe]) (by listed)).2
  obtain ⟨ρ, hρ, -, h', -⟩ := U.at h rfl
  obtain ⟨rfl, rfl, -⟩ := by simpa only [Gen.swiftec_projective_521, regs, List.cons.injEq] using hρ
  exact (swiftec U V h').2

theorem sixth_entries (hp : p % 12 = 11) (h3 : ¬3 ∣ N E) (U : Unfolds R.S.D R.S.κ Gen.own384) (P : Pows12 R.S.D)
    (v : Vector Byte (2 * B.L)) (m : more = named384 := by rfl) :
    B.Map F "sixth_root" v.toList 0 (affine (SixthRoot.MAP E (halves B.L v))) ∧
    B.Affine (B.run F "sixth_root_inverse_in_power_affine" v.toList) 0 (SixthRoot.ALMOST E (halves B.L v)) := by
  subst m
  obtain ⟨a, b, -, e, G⟩ := R.two v
  have s := SixthRoot.stands_MAP (E := E) hp h3 (half a.b) (half b.b)
  rw [← Stands.affine s] at s
  rw [← e]
  exact ⟨R.map (kp := .sixth_root_projective) (ka := .sixth_root_affine) U G (fun h => sixth_root U P h ▸ s) 2 rfl rfl
      (by listed) (by listed),
    R.direct (ka := .sixth_root_inverse_in_power_affine) U G (sixth_root_inverse_in_power U P hp h3) 2 rfl (by listed)⟩

end HashToGroup.Program
