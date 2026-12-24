import RecursiveVerifier.BuiltFieldsCoins
import RecursiveVerifier.NarrowKnowledge
import TowerProofs.ChildMcaCertificate
/-! The verifier at the built field, coins and shapes; one decidable certificate a shape. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
open TowerProofs.BlakeCipher hiding Cl
/-- a list level: row bits, depth, strata, grinding, dimension k <= 2^m, agreement, list bound, MCA bound and its certificate -/
structure Ln where (R d t g k m a L B cm cb cH : ℕ)
/-- the shape string (nfin = 2^mm H, rho = r + 1), the sizes that follow from it, and the certificate: agreement, list bound, MCA bound, (m, b, H) of mca_of -/
structure Shp where
  zk : Bool
  (nb R ns H k0 d0 t0 g0 kk d1 t1 g1 r As mm mh mq li a L B cm cb cH : ℕ)
  /-- no seeded level: ground bits of fold coins, ALL levels; else 0, [] -/
  gf : ℕ
  lv : List Ln
  /-- the words of a region; then lv = the list levels above the seeded one -/
  rx : ByteArray
noncomputable def dE (m : List K) (i : ℕ) : FF := iF ⟨m.getD (3 * i) 0, m.getD (3 * i + 1) 0, m.getD (3 * i + 2) 0⟩
noncomputable def dF (m : List K) (i : ℕ) : KK := iK (m.getD i 0)
def pos (i : ℕ) : ℕ := if i < 63 then 128 + i else if i < 94 then i + 34 else i + 97
namespace Shp
variable (s : Shp) (mb : ℕ → ℕ → ℕ → Bool)
/-- word a of a column, its mask taken off -/
noncomputable def un (e c : List K) (a : ℕ) : FF := ek (c.getD (s.ns + a) 0) + ∑ i ∈ range s.ns, ek (e.getD (a + i) 0) * ek (c.getD i 0)
noncomputable def dc (e c : List K) (ρ : ℕ) : FF := if ρ = 0 then (if s.zk then ∑ i ∈ range 3, yF ^ i * s.un e c (s.R + i) else 0) else trunc s.R (s.un e c) (ρ - 1)
@[reducible] noncomputable def pn : Pn KK FF (Fin s.t1 → Fin (2 ^ s.d1)) (List K) Cl (List K) :=
  ⟨s.t1 * 2 ^ s.d1, s.t1, s.kk, s.mm, s.H, s.r, s.As, s.mh, s.mq, s.li, ptK, yF, dF, dE, dF, ch, seed _, qc s.g1 s.t1 s.d1, ps s.t1 s.d1, good, crd⟩
@[reducible] noncomputable def fr : Fr FF Cl := ⟨s.nb, if s.zk then 2 ^ s.k0 else 0, s.k0 + 5, 96 / 2 ^ (8 - s.k0) * 256 + (166 / 2 ^ (8 - s.k0) + 1) * 2 ^ (8 - s.k0), s.zk,
  fun q r y => if mb q r y then 1 else 0, 0, ptE, be, r6, cd, ch, c2⟩
@[reducible] noncomputable def builtIop : NarrowIop KK FF (Fin s.t1 → Fin (2 ^ s.d1)) (Fin s.t0 → Fin (2 ^ s.d0)) (List K) Cl (List K) :=
  ⟨s.pn, s.fr mb, s.t0 * 2 ^ s.d0, s.t0, s.k0, 8 - s.k0, s.a, s.L, s.B, if s.zk then s.R + 2 + s.ns else 0, pos, s.dc, qc s.g0 s.t0 s.d0, ps s.t0 s.d0⟩
def qk (g t d a : ℕ) : Prop := g + t * d ≤ 64000 ∧ 0 < t ∧ 1 < a ∧ t * 2 ^ d ≤ 2 ^ 32 ∧ ((a - 1) ^ t * 2 ^ 192 + t * (t * 2 ^ d) ^ t) * 2 ^ 132 ≤ 2 ^ g * ((t * 2 ^ d) ^ t * 2 ^ 192)
def ok : Prop := let k := 2 ^ s.mm * s.H; let k2 := 2 ^ s.mm * (s.H + 3) - 1; let n := s.t0 * 2 ^ s.d0; let kd := 2 ^ s.kk * k
  (qk s.g0 s.t0 s.d0 s.a ∧ qk s.g1 s.t1 s.d1 (max s.As (k2 + s.r))) ∧ (k + 3 * s.r + 1 ≤ s.As ∧ s.r + 1 ≤ 1000 ∧ s.r + s.H + 2 ≤ 2 ^ 60 ∧ s.B + s.L * 2 ≤ 2 ^ 60 ∧ s.L ≤ 2 ^ 29) ∧
  (s.H ≤ 2 ^ s.mh ∧ s.mh ≤ s.mq ∧ 3 * 2 ^ s.kk ≤ 2 ^ s.li ∧ k + s.r + 1 ≤ 2 ^ s.mm * 2 ^ s.mq ∧ k2 ≤ 2 ^ s.mm * 2 ^ s.mq) ∧
  (8 - s.k0 + s.k0 = 8 ∧ s.mh + (s.kk + s.mm) = 8 - s.k0 + s.nb) ∧ (s.nb ≤ 20 ∧ s.k0 < s.nb) ∧
  (3 * 2 ^ s.kk) ^ (s.r + 1) * (s.t1 * 2 ^ s.d1).choose (k + 2 * s.r + 1) * 2 ^ 132 ≤ (2 ^ 64) ^ (s.r + 1) * (s.As - (s.r + 1)).choose (k + s.r) ∧
  (n : ℤ) * (s.a - (kd - 1 : ℕ)) < (s.L + 1) * (s.a ^ 2 - n * (kd - 1 : ℕ)) ∧ 0 < kd ∧ kd ≤ s.a ∧ s.a ≤ n ∧ CorrAgreeCount.Cert n (kd - 1) s.a s.cm s.cb s.cH ∧ CorrAgreeCount.bound n (kd - 1) s.a s.cb s.cH ≤ s.B
theorem pt_builtIop : (s.builtIop mb).pt = ptE := funext pt_eq
theorem φ_pt (x) : φ64 ((s.builtIop mb).pt x) = (s.builtIop mb).pt x := φ_io _
theorem φ_dc (e c ρ) : φ64 (s.dc e c (ρ + 1)) = s.dc e c (ρ + 1) := by
  rw [dc, if_neg ρ.succ_ne_zero, trunc]; split; swap; exact map_zero _
  simp only [un, map_add, map_sum, map_mul, ← io_eq, φ_io]
variable [Fintype Cl] {s} (h : s.ok)
include h
theorem pn_ok : s.pn.OK (1 / 2 ^ 132) := by
  obtain ⟨⟨-, q⟩, b, z, -, -, sd, -⟩ := h
  refine ⟨by positivity, fun x y e => ptE_inj q.2.2.2.1 (by simp only [← pt_eq]; exact congrArg _ e), ind, crd_sum, b.1, z, ch_ok ?_, seed_le b.2.1 ?_, q_ok q.1 q.2.1 q.2.2.1 q.2.2.2.2⟩
  · exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) b.2.2.1).trans (pow_add 2 60 132).ge
  · have := b.1; have c : 0 < (s.As - (s.r + 1)).choose (2 ^ s.mm * s.H + s.r) := Nat.choose_pos (by omega)
    rw [card_KK, div_pow, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast sd
theorem builtIop_ok : (s.builtIop mb).OK (1 / 2 ^ 132) := by
  have p := pn_ok h
  obtain ⟨⟨q, -⟩, b, -, z, -, -, j, m⟩ := h
  refine ⟨p, s.pt_builtIop mb ▸ ptE_inj q.2.2.2.1, m.2.1, j, s.pt_builtIop mb ▸ mca_of _ _ _ (ptE_inj q.2.2.2.1) m, ch_ok ?_, q_ok q.1 q.2.1 q.2.2.1 q.2.2.2.2, z, fun e _ _ => by have e : s.zk = false := e; simp [dc, e]⟩
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) b.2.2.2.1).trans (pow_add 2 60 132).ge
theorem fr_ok (Mg) : ({ s.fr mb with Mg := Mg } : Fr FF Cl).OK (2 ^ 31 / Fintype.card FF) :=
  ⟨ch_le le_rfl, c2_le le_rfl, by positivity, ⟨h.2.2.2.2.1.1, by show (if _ then _ else _) < _; split; exacts [Nat.pow_lt_pow_right one_lt_two h.2.2.2.2.1.2, by positivity]⟩,
    fun x a y b e => om_inj cantor 6 (by omega) x (mem_range.1 a) y (mem_range.1 b) e, r6_ok, fun _ _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], fun _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], be_inj⟩
theorem list_ok : (s.L : ℝ) * (2 ^ 31 / Fintype.card FF) ≤ 1 / 2 ^ 132 := by
  have : (s.L : ℝ) ≤ 2 ^ 29 := by exact_mod_cast h.2.1.2.2.2.2
  rw [card_FF]; exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
/-- at the built field and coins: round error 2^-132; the table holds words -/
theorem sound (Mg) : ((s.builtIop mb).V Mg).Safe (1 / 2 ^ 132) (fun T o => ∃ f, (s.builtIop mb).Cd (2 ^ s.k0 + 1) (fun x => (T.headD (fun _ => none) x).map (s.dc o.2)) f ∧
    ∃ w : ℕ → K, (∀ y, (s.builtIop mb).wd f y = ek (w y)) ∧ ({ s.fr mb with Mg := Mg o.1 } : Fr FF Cl).Rel (fun j => ek (o.1.getD j 0)) fun y => ek (w y)) [] :=
  IOP.Safe.mono le_rfl (fun _ _ _ ⟨f, a, b, c⟩ => by choose w e using fun y => φ_fix (b y); rw [show (s.builtIop mb).wd f = fun y => ek (w y) from funext e] at c; exact ⟨f, a, w, e, c⟩)
    (NarrowIop.sound (builtIop_ok mb h) Mg (fun x => fr_ok mb h (Mg x)) (list_ok h) φ64 φ_io s.φ_dc φ_sum)
end Shp
def shZ : Shp := ⟨true, 12, 52, 8, 31, 6, 13, 48, 21, 5, 13, 16, 16, 101, 862, 4, 5, 6, 7, 79159, 979, 160653212375964, 294, 1465, 289712, 0, [], .empty⟩
def shY : Shp := ⟨true, 13, 52, 8, 32, 6, 14, 49, 19, 5, 13, 18, 16, 179, 1690, 5, 5, 6, 7, 162332, 2270, 4146663891478197, 687, 3402, 1564717, 0, [], .empty⟩
def shS : Shp := ⟨false, 12, 52, 0, 18, 6, 14, 37, 21, 5, 14, 13, 21, 74, 547, 4, 5, 5, 7, 75776, 258, 1603859929781, 47, 385, 12599, 0, [], .empty⟩
/-- the seeded seal shape where merging has no bound on depth; shS is the seeded seal shape under a bound -/
def shO : Shp := ⟨false, 11, 52, 0, 31, 6, 14, 36, 21, 4, 14, 14, 20, 112, 895, 4, 5, 6, 6, 69590, 223, 883936422829, 38, 332, 8886, 0, [], .empty⟩
theorem shapes_ok : shZ.ok ∧ shY.ok ∧ shS.ok ∧ shO.ok := by
  simp only [Shp.ok, Shp.qk, Nat.choose_eq_descFactorial_div_factorial]; and_intros <;> decide +kernel
#print axioms shapes_ok
#print axioms Shp.builtIop_ok
#print axioms Shp.fr_ok
#print axioms Shp.sound
end RecursiveVerifier
