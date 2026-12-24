import InnerStatements
import TowerProofs.PinFreeCertificates
/-! Evidence that the statements of InnerStatements.lean are not empty: the numerical hypotheses hold at the
page's sizes and fail just beyond them, and broken verifiers lose the games. -/
namespace InnerWitnesses
open TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits LedgerRules.ChainCircuits

/-! ## Sizes -/
/-- The shape part of Lf.Ok holds at the page's sizes: V (k = 1296, w = 644, n1 = 1878, r0 = 176, 13 bits) and S (1392, 596, 1985, 186, 15) -/
def shp (nwd NB rho gq : ℕ) : ReferenceVerifier.NL := ⟨25, 10, 1, rho, gq, 8, 15, NB, 12, nwd, 0, cbQ, #[], [], fun _ _ _ => 0, fun _ => #[], 1, 0, 4⟩
theorem shape_V : (shp 34 2512 177 13).Sh ∧ (shp 34 2512 177 13).kd = 1296 := ⟨⟨rfl, rfl, by decide +kernel, 1878, by simp only [CellTableRel.nlX, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel⟩, by decide +kernel⟩
theorem shape_S : (shp 28 2720 187 15).Sh ∧ (shp 28 2720 187 15).kd = 1392 := ⟨⟨rfl, rfl, by decide +kernel, 1985, by simp only [CellTableRel.nlX, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel⟩, by decide +kernel⟩
/-- The seed round's condition only gets easier as A grows and the query round's only harder, so one A that fails both refutes all. -/
theorem no_cert {x n w H ρ t gq : ℕ} (a : ℕ)
    (h1 : ¬ w ^ ρ * n.choose (16 * H + 2 * (ρ - 1) + 1) * 2 ^ (132 + x) ≤ (2 ^ 64) ^ ρ * (a - ρ).choose (16 * H + (ρ - 1)))
    (h2 : ¬ ((max a (16 * H + 127 + (ρ - 1)) - 1) ^ t * 2 ^ 128 + t * n ^ t) * 2 ^ (132 + x) ≤ 2 ^ gq * (n ^ t * 2 ^ 128)) :
    ¬ ∃ A, CellTableRel.nlX x n w H ρ A t gq := by
  rintro ⟨A, -, -, -, c1, c2⟩
  rcases le_total A a with l | l
  · exact h1 (c1.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right l _))))
  · exact h2 ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right (max_le_max_right _ l) _) _)) _)).trans c2)
/-- With one query or one grinding bit less, or one more bit of margin, no agreement A gives a certificate. -/
theorem wallet_sharp : (¬ ∃ A, CellTableRel.nlX 0 (24 * 2 ^ 11) 644 81 177 A 24 13) ∧ (¬ ∃ A, CellTableRel.nlX 0 (25 * 2 ^ 11) 644 81 177 A 25 12) ∧ ¬ ∃ A, CellTableRel.nlX 1 (25 * 2 ^ 11) 644 81 177 A 25 13 := by
  refine ⟨no_cert 1844 ?_ ?_, no_cert 1844 ?_ ?_, no_cert 1844 ?_ ?_⟩ <;> (try simp only [Nat.choose_eq_descFactorial_div_factorial]) <;> decide +kernel
/-- The history proof's certificate refuses 141 bits, one query or one grinding bit less, and a list of 32. -/
theorem history_sharp : ¬ cert 141 [s1, s2] s0 ∧ ¬ cert 140 [s1, s2] {s0 with t := 43} ∧ ¬ cert 140 [s1, s2] {s0 with g := 19} ∧ ¬ cert 140 [s1, s2] {s0 with L := 32} := by
  simp only [cert, HiddenFolds.Sh.q, HiddenFolds.Sh.j, HiddenFolds.Sh.nx]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
section
open Finset
/-- The levels of the batch and block proofs, as in the appendix of the page on folded openings, with margin 4. -/
def lvP : List LvC := [
  /- batch 1 -/ ⟨4, 4, 16, 524288, 47104, 67, 17, 11, 1, 524288, 157402, 371, 279, 724, [354]⟩,
  /- batch 2 -/ ⟨4, 4, 12, 131072, 2944, 43, 17, 11, 1, 131072, 19691, 90, 256, 1116, [345]⟩,
  /- batch 3 -/ ⟨4, 4, 8, 32768, 184, 32, 16, 11, 1, 32768, 2457, 21, 215, 1878, [338]⟩,
  /- block 0.0 -/ ⟨4, 8, 17, 1048576, 23040, 42, 19, 13, 1, 1048576, 155454, 138, 128, 17866, [504]⟩,
  /- block 0.1 -/ ⟨4, 4, 13, 1048576, 1440, 24, 19, 13, 1, 1048576, 38897, 159, 663, 9741, [961]⟩,
  /- block 0.2 -/ ⟨4, 3, 10, 65536, 180, 28, 16, 11, 1, 65536, 3453, 52, 362, 1116, [444]⟩,
  /- block 1.0 -/ ⟨4, 8, 17, 2097152, 44800, 41, 21, 13, 1, 2097152, 306568, 276, 152, 16384, [458]⟩,
  /- block 1.1 -/ ⟨4, 4, 13, 524288, 2800, 31, 19, 13, 1, 524288, 38333, 79, 663, 9741, [961]⟩,
  /- block 1.2 -/ ⟨4, 4, 9, 524288, 175, 20, 18, 13, 1, 524288, 9572, 76, 512, 12633, [857]⟩,
  /- block 2.0 -/ ⟨4, 8, 17, 4194304, 88320, 41, 21, 13, 1, 4194304, 608736, 554, 165, 17866, [458]⟩,
  /- block 2.1 -/ ⟨4, 4, 13, 1048576, 5520, 30, 19, 13, 1, 1048576, 76123, 159, 663, 9741, [961]⟩,
  /- block 2.2 -/ ⟨4, 4, 9, 262144, 345, 24, 18, 13, 1, 262144, 9509, 37, 430, 10623, [858]⟩,
  /- block 3.0 -/ ⟨4, 8, 18, 4194304, 176384, 50, 20, 13, 1, 4194304, 860212, 556, 165, 17866, [485]⟩,
  /- block 3.1 -/ ⟨4, 4, 14, 2097152, 11024, 30, 19, 13, 1, 2097152, 152152, 321, 663, 8933, [1001]⟩,
  /- block 3.2 -/ ⟨4, 4, 10, 524288, 689, 24, 18, 13, 1, 524288, 19017, 76, 512, 10623, [866]⟩,
  /- block 4.0 -/ ⟨4, 8, 19, 8388608, 354304, 49, 22, 13, 1, 8388608, 1724203, 1112, 165, 15024, [479]⟩,
  /- block 4.1 -/ ⟨4, 4, 15, 2097152, 22144, 35, 19, 11, 1, 2097152, 216497, 1527, 279, 939, [391]⟩,
  /- block 4.2 -/ ⟨4, 4, 11, 524288, 1384, 27, 21, 13, 1, 524288, 26949, 78, 558, 11585, [986]⟩,
  /- block 4.3 -/ ⟨4, 3, 8, 131072, 173, 24, 18, 13, 1, 131072, 4756, 20, 663, 8192, [1236]⟩,
  /- block 5.0 -/ ⟨4, 8, 20, 8388608, 708608, 63, 21, 13, 1, 8388608, 2438277, 1116, 165, 15024, [505]⟩,
  /- block 5.1 -/ ⟨4, 4, 16, 2097152, 44288, 40, 21, 13, 1, 2097152, 304866, 327, 724, 8192, [1067]⟩,
  /- block 5.2 -/ ⟨4, 4, 12, 1048576, 2768, 27, 19, 11, 1, 1048576, 54275, 739, 256, 1217, [369]⟩,
  /- block 5.3 -/ ⟨4, 4, 8, 262144, 173, 23, 19, 11, 1, 262144, 6790, 173, 197, 1722, [338]⟩,
  /- block 6.0 -/ ⟨4, 8, 21, 16777216, 1413120, 63, 21, 13, 1, 16777216, 4869504, 2240, 181, 15024, [513]⟩,
  /- block 6.1 -/ ⟨4, 4, 17, 4194304, 88320, 40, 21, 13, 1, 4194304, 608874, 658, 724, 7512, [1094]⟩,
  /- block 6.2 -/ ⟨4, 4, 13, 1048576, 5520, 30, 19, 13, 1, 1048576, 76123, 159, 663, 9741, [961]⟩,
  /- block 6.3 -/ ⟨4, 4, 9, 524288, 345, 23, 19, 11, 1, 524288, 13608, 348, 215, 1448, [324]⟩]
/-- The first level of the batch proof, at unique decoding. -/
def lvU : UdC := ⟨4, 7, 20, 2097152, 753664, 204, 20, 11, 1427109, 1025, 2046, 673445, 196, 223347, 198⟩
/-- The level certificates inside GoodU and OkS hold at all 28 levels. -/
theorem levels_ok : lvP.all LvC.ok = true ∧ lvU.ok ∧ ∀ c ∈ lvP, c.R = 8 → c.n + (c.D + 4 + ∑ h ∈ range c.R, max 1 (c.th.getD h 1)) * (c.d + 1) ≤ 2 ^ c.gf * (c.d + 1) := by
  unfold UdC.ok udOK; decide +kernel
/-- With half the queries, every pinned level is refused. -/
theorem levels_half : (lvP.all fun c => !LvC.ok { c with t := c.t / 2 }) = true := by decide +kernel
end

/-! ## Games -/
/-- A verifier that accepts everything fails Safe for a false relation. -/
theorem accept_all {C S : Type} [Fintype C] [Nonempty C] {ε : ℝ} (h : ε < 1) : ¬ IOP.Safe ε (fun _ (_ : Unit) => False) (.send 0 fun _ => .coin 0 fun _ => .ret () : IOP Unit C S Unit) [] := by
  intro s; have := s (); simp only [IOP.Safe, not_false_eq_true, Finset.filter_true, Finset.card_univ] at this
  have p : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  nlinarith
open Classical ChildLayoutSteps in
/-- The game of knowH is live: a verifier that accepts when its one challenge lies in P, for a false relation, loses to one query whenever the answer lies in P. -/
theorem one_query_history (N : HF) (h : N.cm 0 = 0) (P : Rows.Out → Prop) (ω : bun.ideal.Ω) :
    let z : Rows.In := ⟨N.fd, cT (MaskedVerifierText.tg 1 0 0 0), default, default⟩
    let A : OP _ (Rows.In × Cell) Unit := .ask (.inl z) fun _ => .ret ()
    (A.calls (bun.ideal.ans ω)).length = 1 ∧ (P (BlakeCipher.outp z.cv (bun.cell ω z 0)) →
      ¬ N.Know (.send 8 fun _ => .coin 0 fun c => if P (c 0) then .ret () else .rej) (fun _ _ => False) (bun.ideal.log ω A ∅)) := by
  intro z A
  refine ⟨rfl, fun p k => (k () ?_).elim fun _ x => x.2⟩
  have o : own z = (z, 0) := if_neg (show ¬ cT (MaskedVerifierText.tg 1 0 0 0) = cT (MaskedVerifierText.tg 2 0 (jx (MaskedVerifierText.tg 1 0 0 0)) (ix (MaskedVerifierText.tg 1 0 0 0))) by unfold cT; intro e; injection e with _ _ e; revert e; decide +kernel)
  refine Ex.step (z := z) (y := BlakeCipher.outp z.cv (bun.cell ω z 0)) (k' := fun c => if P (c 0) then .ret () else .rej) ⟨⟨rfl, by decide +kernel⟩, by decide⟩ ⟨bun.cell ω z, ?_, by rw [o]⟩ (if_pos h).symm fun c a => ?_
  · rw [o]; exact bun.ideal.calls_log ω A ∅ _ (.head _)
  · rw [if_pos (a.1 ▸ p)]; exact .ret
/-- Such a format exists for every first state d. -/
theorem history_format (d : Rows.D) : ∃ N : ChildLayoutSteps.HF, N.fd = d ∧ N.cm 0 = 0 :=
  ⟨⟨fun _ _ => 0, fun _ _ _ _ => rfl, d, fun n => n, fun _ => 0, fun _ _ => 0, fun _ _ => []⟩, rfl, rfl⟩
/-- The state of a wallet proof's first step: the first state d in lanes 0 to 3, the step's tag in lane 20, and zero elsewhere. -/
def first (d : Rows.D) : FamilyFormats.St := fun i =>
  if i = 0 then d.a else if i = 1 then d.b else if i = 2 then d.c else if i = 3 then d.d else if i = 20 then 0x100000000#64 else 0
open Classical FamilyFormats in
/-- The same for a wallet format over Keccak-f, with any set C of first states: the query is the first step under the format's first state, and the broken verifier loses whenever the answer lies in P. -/
theorem one_query_wallet {C hd} (N : KFm ⟨false, 63, C, hd⟩) (f : N.X) (h : N.ncap f ≠ 1) (P : St → Prop) (ω : (ideal Lf.κ0 Lf.h0).Ω) :
    let z := first (N.cid f)
    let A : OP _ (St × FamilyFormats.Cell Lf.κ0) Unit := .ask (.inl z) fun _ => .ret ()
    (IsStep ⟨false, 63, C, hd⟩ z ∧ jj ⟨false, 63, C, hd⟩ z = 0 ∧ d4 z 0 = N.cid f) ∧ (A.calls ((ideal Lf.κ0 Lf.h0).ans ω)).length = 1 ∧ (P (ω none z) →
      ¬ N.Know (fun _ => .send 0 fun _ => .coin 0 fun c => if P c.1 then .ret () else .rej) (fun _ _ _ => False) ((ideal Lf.κ0 Lf.h0).log ω A ∅)) := by
  intro z A
  have k1 : kind Lf.κ0 z = 1 := (by decide : (0x100000000#64).toNat / 2 ^ 32 % 2 ^ 8 = 1)
  have s : IsStep ⟨false, 63, C, hd⟩ z := ⟨⟨by have k2 : kind ⟨false, 63, C, hd⟩ z = 1 := k1; omega, fun _ => rfl⟩, k1⟩
  have j : jj ⟨false, 63, C, hd⟩ z = 0 := (by decide : (0x100000000#64).toNat / 2 ^ 40 % 2 ^ 16 = 0)
  refine ⟨⟨s, j, rfl⟩, rfl, fun p k => (k f () ?_).elim fun _ x => x.2⟩
  have e : some (N.cid f) = some (d4 z 0) := rfl
  rw [e]
  refine Ex.step (y := ω none z) (n' := 0) (n'' := 0) (k' := fun c => if P c.1 then .ret () else .rej) s j
    ⟨_, (ideal Lf.κ0 Lf.h0).calls_log ω (.ask (.inl z) fun _ => .ret ()) ∅ _ (.head _), shows_fwd _ _ ω z⟩ (if_neg fun x => h x.symm).symm fun c a => ?_
  rw [if_pos (a.1 ▸ p)]; exact .ret
/-- Such a format exists for every first state d, with as many opening steps as V has. -/
theorem wallet_format (d : Rows.D) : ∃ (N : FamilyFormats.KFm ⟨false, 63, {d}, 0⟩) (f : N.X), N.cid f = d ∧
    N.ncap f = (shp 34 2512 177 13).nblk (shp 34 2512 177 13).nc ∧ N.ncap f ≠ 1 :=
  ⟨⟨Unit, fun _ => d, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => _, fun _ i => i, fun _ _ => 1, fun _ _ => 0⟩, (), rfl, rfl,
    show (shp 34 2512 177 13).nblk (shp 34 2512 177 13).nc ≠ 1 by decide +kernel⟩
end InnerWitnesses
