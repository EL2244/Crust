import Proof.Program.Link384
import Proof.Program.Link521
import Proof.Program.DeriveEntries
import Proof.Program.OtherEntries
import Proof.Program.Suites
import Proof.Program.Lengths
import Proof.Program.Linked
import Proof.Program.Cost384
import Proof.Program.Cost521
/-! # The claims on the C programs -/
namespace HashToGroup.Claim.Code
open Standards Sp800186 HashToGroup.Code Baseline Rfc9380 HashToGroup.Program
open Rfc8017 (OS2IP)
open NistP.Word (Implements)

theorem derive : OnAll fun E B F => ∀ v u : Vector Byte (2 * B.L),
    (∀ f ∈ ["derive_a_projective", "derive_a_serial_projective", "derive_b_projective"],
      B.Triple (B.run F f v.toList) 0 (DERIVE E B.L v)) ∧
    (∀ f ∈ ["derive_a_affine", "derive_a_serial_affine", "derive_b_affine", "derive_c_affine", "derive_ac_affine",
        "derive_c_gcd_affine"], B.Affine (B.run F f v.toList) 0 (affine (DERIVE E B.L v))) ∧
    (let y := B.run F "derive_d_x_only" v.toList
     B.Is 8 (B.at y 0) (formD E (mix (halves B.L v))).1 ∧ B.Is 8 (B.at y 1) (formD E (mix (halves B.L v))).2) ∧
    (let y := B.run F "derive_b_x2_projective" (v.toList ++ u.toList)
     B.Triple y 0 (DERIVE E B.L v) ∧ B.Triple y 1 (DERIVE E B.L u)) ∧
    (let y := B.run F "derive_b_x2_affine" (v.toList ++ u.toList)
     B.Affine y 0 (affine (DERIVE E B.L v)) ∧ B.Affine y 1 (affine (DERIVE E B.L u))) :=
  ⟨on384 fun _ _ R _ _ _ _ => have := admissible.1; derive_entries R,
    on521 fun _ _ R _ _ _ => have := admissible.2; derive_entries R⟩

theorem fourth_root : OnAll fun E B F => ∀ v u : Vector Byte (2 * B.L),
    (∀ f ∈ ["fourth_root_written", "fourth_root_shared", "fourth_root_forward"],
      B.Map F f v.toList 0 (affine (FourthRoot.DERIVE E B.L v))) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 0 (affine (FourthRoot.DERIVE E B.L v)) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 1 (affine (FourthRoot.DERIVE E B.L u)) ∧
    B.Affine (B.run F "fourth_root_inverse_in_power_affine" v.toList) 0 (FourthRoot.ALMOST E (halves B.L v)) :=
  ⟨on384 fun _ _ R _ κ _ _ => have := admissible.1; fourth_root_entries R (by decide +kernel) (κ ▸ fa384),
    on521 fun _ _ R _ κ _ => have := admissible.2; fourth_root_entries R (by decide +kernel) (κ ▸ fa521)⟩

theorem rfc9380_384 : On384 fun B F =>
    let Z := Rfc9380.P384.Z
    let sqrt := sqrt_ts_ct Z
    (∀ bytes : Vector Byte (2 * 72),
      let u0 := GF.ofNat _ (OS2IP (bytes.toList.take 72))
      let u1 := GF.ofNat _ (OS2IP (bytes.toList.drop 72))
      let P := sswuTwice E384 sqrt Z u0 u1
      B.Map F "sswu_hash" bytes.toList 0 P ∧ B.Map F "sswu_hash_serial" bytes.toList 0 P ∧
      B.Affine (B.run F "sswu_hash_forward_affine" bytes.toList) 0 P ∧
      B.Affine (B.run F "sswu_hash_inverse_in_power_affine" bytes.toList) 0 (sswuTwiceAlmost E384 sqrt Z u0 u1) ∧
      ∀ DST msg, P384_XMD_SHA384_SSWU_RO.expand_message msg DST (2 * 72) = some bytes →
        P384_XMD_SHA384_SSWU_RO.encode DST msg = some P) ∧
    ∀ bytes : Vector Byte 72,
      let P := sswu E384 sqrt Z (.ofNat _ (OS2IP bytes.toList))
      B.Map F "sswu_encode" bytes.toList 0 P ∧ B.Affine (B.run F "sswu_encode_inverse_in_power_affine" bytes.toList) 0 P ∧
      ∀ DST msg, P384_XMD_SHA384_SSWU_NU.expand_message msg DST 72 = some bytes →
        P384_XMD_SHA384_SSWU_NU.encode DST msg = some P :=
  on384 fun _ _ R _ κ _ _ =>
    have := admissible.1
    have C := κ ▸ swu384
    ⟨fun bytes => have ⟨a, b, c, d⟩ := hash_entries R C isSqrt384 bytes; ⟨a, b, c, d, fun _ _ => suite384_ro⟩,
      fun bytes => have ⟨a, b⟩ := encode_entries R C isSqrt384 bytes; ⟨a, b, fun _ _ => suite384_nu⟩⟩

theorem rfc9380_521 : On521 fun B F =>
    let Z := Rfc9380.P521.Z
    let sqrt := sqrt_ts_ct Z
    (∀ bytes : Vector Byte (2 * 98),
      let u0 := GF.ofNat _ (OS2IP (bytes.toList.take 98))
      let u1 := GF.ofNat _ (OS2IP (bytes.toList.drop 98))
      let P := sswuTwice E521 sqrt Z u0 u1
      B.Map F "sswu_hash" bytes.toList 0 P ∧ B.Map F "sswu_hash_serial" bytes.toList 0 P ∧
      B.Affine (B.run F "sswu_hash_forward_affine" bytes.toList) 0 P ∧
      B.Affine (B.run F "sswu_hash_inverse_in_power_affine" bytes.toList) 0 (sswuTwiceAlmost E521 sqrt Z u0 u1) ∧
      ∀ DST msg, P521_XMD_SHA512_SSWU_RO.expand_message msg DST (2 * 98) = some bytes →
        P521_XMD_SHA512_SSWU_RO.encode DST msg = some P) ∧
    ∀ bytes : Vector Byte 98,
      let P := sswu E521 sqrt Z (.ofNat _ (OS2IP bytes.toList))
      B.Map F "sswu_encode" bytes.toList 0 P ∧ B.Affine (B.run F "sswu_encode_inverse_in_power_affine" bytes.toList) 0 P ∧
      ∀ DST msg, P521_XMD_SHA512_SSWU_NU.expand_message msg DST 98 = some bytes →
        P521_XMD_SHA512_SSWU_NU.encode DST msg = some P :=
  on521 fun _ _ R _ κ _ =>
    have := admissible.2
    have C := κ ▸ swu521
    ⟨fun bytes => have ⟨a, b, c, d⟩ := hash_entries R C isSqrt521 bytes; ⟨a, b, c, d, fun _ _ => suite521_ro⟩,
      fun bytes => have ⟨a, b⟩ := encode_entries R C isSqrt521 bytes; ⟨a, b, fun _ _ => suite521_nu⟩⟩

theorem others : OnAll fun {p} _ E B F => ∀ (t : Vector Byte B.L) (v : Vector Byte (2 * B.L)),
    let h := halves (p := p) B.L v
    B.Map F "total_branch" t.toList 0 (affine (TOTAL E (half t.toList))) ∧
    B.Map F "total_twice" v.toList 0 (totalTwice E h.1 h.2) ∧ B.Map F "total_twice_serial" v.toList 0 (totalTwice E h.1 h.2) ∧
    B.Map F "two_symbols" v.toList 0 (twoSymbols E h.1 h.2) ∧ E.OnCurve (twoSymbols E h.1 h.2) :=
  ⟨on384 fun _ _ R _ _ _ _ => have := admissible.1; other_entries R,
    on521 fun _ _ R _ _ _ => have := admissible.2; other_entries R⟩

theorem swiftec : ∃ c : Swift P521.p, c.Valid E521 ∧ On521 fun B F => ∀ v : Vector Byte (2 * B.L),
    let P := Baseline.swiftec c (halves B.L v).1 (halves B.L v).2 (v.toList.headD 0).msb
    B.Map F "swiftec" v.toList 0 P ∧ E521.OnCurve P :=
  ⟨_, swift521.1, on521 fun _ _ R l κ U => have := admissible.2; fun v => κ ▸ swift_entries R (by omega) U (κ ▸ swift521) v⟩

theorem sixth_root : On384 fun B F => ∀ v : Vector Byte (2 * B.L),
    B.Map F "sixth_root" v.toList 0 (affine (SixthRoot.MAP E384 (halves B.L v))) ∧
    B.Affine (B.run F "sixth_root_inverse_in_power_affine" v.toList) 0 (SixthRoot.ALMOST E384 (halves B.L v)) :=
  on384 fun _ _ R _ _ U P v => have := admissible.1
    sixth_entries R Sums.sixth_root_numbers.1 Sums.sixth_root_numbers.2.1 U P v

theorem powers : OnAll fun {p} _ _ B F =>
    ∀ e ∈ [("p1d4", (p + 1) / 4), ("m3d4", (p - 3) / 4), ("p1d8", (p + 1) / 8), ("m7d8", (p - 7) / 8)], ∀ x, B.mag 8 (B.at x 0) →
      B.Is 1 (B.at (B.own F ("pow_" ++ e.1) x) 0) (B.fe p (B.at x 0) ^ e.2) ∧
      (B.mag 8 (B.at x 1) → ∀ i < 2, B.Is 1 (B.at (B.own F ("pow2_" ++ e.1) x) i) (B.fe p (B.at x i) ^ e.2)) :=
  ⟨on384 fun _ _ R _ _ _ _ => power_entries R, on521 fun _ _ R _ _ _ => power_entries R⟩

theorem counts : (∀ e ∈ counts384, B384.cost e.1 = e.2) ∧ (∀ e ∈ counts521, B521.cost e.1 = e.2) :=
  ⟨fun e m => by simpa using List.all_eq_true.1 counts384_ok e m, fun e m => by simpa using List.all_eq_true.1 counts521_ok e m⟩

theorem quoted_counts : ∀ B ∈ [B384, B521], ∀ e ∈ [("derive_b_projective", 4, 5, 3), ("fourth_root_written_projective", 33, 10, 8),
    ("fourth_root_shared_projective", 31, 9, 6), ("fourth_root_forward_projective", 34, 10, 6)],
    ((B.cost e.1).M, (B.cost e.1).S, (B.cost e.1).C) = e.2 := by
  have (B : Build) (l : List (String × Cost)) (h : ∀ e ∈ l, B.cost e.1 = e.2) (f c) (m : l.lookup f = some c) : B.cost f = c :=
    h (f, c) (by obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 m; simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [this B384 _ counts.1 _ ((counts384.lookup _).get (by decide +kernel)) (Option.some_get _).symm]; decide +kernel)
    | (rw [this B521 _ counts.2 _ ((counts521.lookup _).get (by decide +kernel)) (Option.some_get _).symm]; decide +kernel)

theorem no_branch : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes], ∀ f, some f ∈ B.code → ∀ s ∈ f.body, straight s := by
  have : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes], B.code.all (·.all (·.body.all straight)) = true := by decide +kernel
  exact fun B m f h s hs => List.all_eq_true.1 (List.all_eq_true.1 (this B m) _ h) s hs

theorem portable_linked : (∀ F, Portable384 F → Linked B384 F P384.p ∧ Returned B384 F) ∧
    (∀ F, Portable521 F → Linked B521 F P521.p ∧ Returned B521 F) :=
  ⟨fun _ h => ⟨portable_linked384 h, returned384 h.2.1⟩, fun _ h => ⟨portable_linked521 h, returned521 h.2.1⟩⟩

theorem lengths : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes],
    let wide := if B.L = 48 then 72 else 98
    ∀ g ∈ [(2 * B.L, ["derive_a", "derive_a_serial", "derive_b", "derive_c", "derive_ac", "derive_c_gcd", "derive_d",
        "fourth_root_written", "fourth_root_shared", "fourth_root_forward", "fourth_root_inverse_in_power", "total_twice",
        "total_twice_serial", "two_symbols", "sixth_root", "sixth_root_inverse_in_power", "swiftec"], 1),
      (B.L, ["total_branch"], 1), (4 * B.L, ["derive_b_x2", "fourth_root_forward_x2"], 2),
      (wide, ["sswu_encode", "sswu_encode_inverse_in_power"], 1),
      (2 * wide, ["sswu_hash", "sswu_hash_serial", "sswu_hash_forward", "sswu_hash_inverse_in_power"], 1)],
    ∀ f ∈ g.2.1, ∀ s ∈ [("_projective", 3 * B.n), ("_affine", 2 * B.L), ("_x_only", 2 * B.n)],
      ∀ l ∈ B.lengths (f ++ s.1), l = (g.1, g.2.2 * s.2) :=
  Program.lengths

theorem public_counts : (∀ e ∈ counts384, (B384Lanes.cost e.1).secret = 0) ∧ (∀ e ∈ counts521, (B521Lanes.cost e.1).secret = 0) := ⟨public384, public521⟩

theorem linked : (∀ B ∈ [B384, B384Lanes], ∃ F, Linked B F P384.p) ∧ (∀ B ∈ [B521, B521Lanes], ∃ F, Linked B F P521.p) ∧
    (∃ F, Portable384 F) ∧ ∃ F, Portable521 F :=
  ⟨linked384, linked521, closed384, closed521⟩

theorem open_routines : (∀ B ∈ [B384, B521, B384Lanes, B521Lanes], B.Leaves B.bound) ∧
    R384.Leaves (inRuns384.map (R384.libName ·.1)) ∧ R521.Leaves (inRuns521.map (R521.libName ·.1)) ∧
    Fit B384 R384 Field.code portable384 inRuns384 ∧ Fit B521 R521 Field.code portable521 inRuns521 :=
  ⟨Program.open_routines.1, Program.open_routines.2.1, Program.open_routines.2.2, Program.fit⟩

theorem entries : (∀ B ∈ [B384, B384Lanes], ∀ e ∈ counts384, (B.lengths e.1).isSome) ∧
    (∀ B ∈ [B521, B521Lanes], ∀ e ∈ counts521, (B.lengths e.1).isSome) ∧ counts384.length = 41 ∧ counts521.length = 40 :=
  Program.entries

end HashToGroup.Claim.Code
