import TowerZeroKnowledge.BuiltShapes
import TowerZeroKnowledge.WordMass
/-! The hypotheses of completeness and hiding for the wallet proof, but for those on the challenges, hold together at the shapes V and S. -/
open Finset Classical
set_option exponentiation.threshold 6000
set_option maxRecDepth 20000
namespace TowerProofs
/-- the zero table meets a relation exactly when its public words are zero -/
theorem NL.rel_zero {F K Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2] [Fintype Cell] {N : NL F K Cell} {ε : ℝ} (h : N.OK ε) (w : ℕ) {px : ℕ → K} :
    N.Rel (N.bits w 0) px ↔ ∀ i < 16, px i = 0 := by
  have z : ∀ c < 16, N.cd 0 c = 0 := fun c l => by
    have e : (univ.filter fun i : Fin 16 => N.cd 0 i = 1) = ∅ := h.bs (by
      have := h.cd.2 0
      rw [map_zero, ← Fin.sum_univ_eq_sum_range fun c => N.bs c * N.cd 0 c] at this
      simp only [sum_empty, sum_filter]
      exact (sum_congr rfl fun i _ => by rcases h.cd.1 0 i with a | a <;> simp [a]).trans this.symm)
    exact (h.cd.1 0 c).resolve_right fun a => filter_eq_empty_iff.mp e (mem_univ ⟨c, l⟩) a
  have s : ∀ I y, N.sym w 0 I y = 0 := fun I y => by
    simp only [NL.sym, NL.sy, trunc]; split_ifs; swap; rfl
    cases N.ro _ y <;> simp [trunc]
  have a : ∀ g I, N.ws g (N.bits w 0 I) = 0 := fun g I =>
    sum_eq_zero fun y m => by rw [NL.bits, s, z _ (mem_range.mp (mem_product.mp m).2), mul_zero]
  have g : ∀ g, N.gv (N.bits w 0) g = 0 := fun g => sum_eq_zero fun I _ => a _ I
  have f : ∀ l k, N.form (N.bits w 0) l k 0 = 0 := fun l k => funext₂ fun I p => by simp [NL.form, a, dot]
  have o : ∀ l, N.low (N.bits w 0) l = 0 := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => exact funext₂ fun I p => by simp [NL.low, ih, f]
  exact ⟨fun r i l => by simpa [g] using r.2.2 i l,
    fun r => ⟨fun I _ k _ => ⟨0, 0, fun η => by simp [dot, NL.top, NL.tform, o, f, g]⟩, fun l _ I _ p _ => by simp [NL.Rt, o], fun i l => by simp [g, r i l]⟩⟩
namespace CellTableRel
open TowerField PT
attribute [local irreducible] instFintypeQ
/-- an answer: a word of ground bits and 256 challenge words -/
def walletCoin : Coin (Q × (Fin 256 → Q)) := ⟨256, Prod.fst, Prod.snd, fun _ => le_rfl⟩
/-- one product row on the words 130, 131, 132 of the first call -/
def walletGlue (k s I : ℕ) : Lc := if k < 3 ∧ s = 0 ∧ I = 0 then [(130 + k, ⟨1#64, 0#64, 0#64⟩)] else []
theorem io_onto (x : fix Q 64) : ∃ a, io thQ a = x := by
  have i : Function.Injective fun a : TowerField.K => (⟨io thQ a, io_fix a⟩ : fix Q 64) := fun x y e =>
    BitVec.xor_eq_zero_iff.mp (congrArg T.c0 (io_inj th_root (t := ⟨_, 0#64, 0#64⟩)
      ⟨(io_xor _ CharTwo.two_eq_zero _ _).trans (CharTwo.add_eq_zero.mpr (congrArg Subtype.val e)), io_zero _, io_zero _⟩))
  let _ : Fintype TowerField.K := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
  have c : Fintype.card TowerField.K = 2 ^ 64 := by rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  obtain ⟨a, e⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨i, le_antisymm (Fintype.card_le_of_injective _ i) ((fix_le (K := Q) (n := 64) (by omega)).trans c.ge)⟩).2 x
  exact ⟨a, congrArg Subtype.val e⟩
theorem wallet_shape : ∀ s ∈ [(81, 39, 176, 1878, 13), (87, 36, 186, 1985, 15)], let (H, nr, r, As, gq) := s
    Shp walletCoin walletCoin 1 12 32 H nr walletGlue 140 25 11 r As gq 0 24 (mkAll 32 (8 * (nr * 2 ^ 1))) := by
  have c : ∀ c, (∃ k s I, c ∈ (walletGlue k s I).map (·.1)) ∨ (140 ≤ c ∧ c < 140 + 16) → c % 256 < 122 + 2 * 36 := by
    rintro c (⟨k, s, I, m⟩ | m); swap; omega
    unfold walletGlue at m; split_ifs at m with a <;> simp at m; omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨(shp ?_ le_rfl (by decide) (by omega) fun x m => by have := c x m; omega).2, (shp ?_ le_rfl (by decide) (by omega) c).2⟩ <;>
    simp only [nlX, Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
/-- At both shapes, with error 2^-132 a round: the conditions on the circuit, the commitment, the masks and the encodings hold together,
and every masking of the zero table is a valid witness for the public words 0. The zero table is not valid for the public words 1. -/
theorem wallet_instance : ∀ H nr r As gq, (H, nr, r, As, gq) ∈ [(81, 39, 176, 1878, 13), (87, 36, 186, 1985, 15)] →
    let N := nlQ walletCoin 1 12 32 H nr id walletGlue 140 0 0; let mk := mkAll 32 (8 * (nr * 2 ^ 1))
    ∃ P : SP F16 Q Sd (Fin 4 → Q) (List Q) (Q × (Fin 256 → Q)) (List Q), (P.n, P.H, P.r, P.As, P.t) = (25 * 2 ^ 11, H, r, As, 25) ∧
      N.OK (1 / 2 ^ 132) ∧ P.OK (1 / 2 ^ 132) ∧ N.kd = 16 * P.H ∧ (Q.of 2 ≠ 0 ∧ Q.of 2 ≠ 1) ∧ (∀ m, P.dK m = (m.getD · 0)) ∧
      (∀ g : ℕ → P.kk, ∀ i < P.K1, P.dG (vec P.K1 (g ·)) i = g i) ∧
      (∀ g : ℕ → F16, ∀ i < 16 * P.H + 127, P.dF (vec (16 * P.H + 127) fun i => algebraMap F16 Q (g i)) i = g i) ∧
      (∀ (e : ℕ → F16) (z : Q), z ∈ P.kk → P.d0 (vec P.w (fun i => algebraMap F16 Q (e i)) ++ [z]) = z ∧
        ∀ i < P.w, P.dU (vec P.w (fun i => algebraMap F16 Q (e i)) ++ [z]) i = e i) ∧
      N.HZ P.w P.t mk (J1 1 nr) (range 24) ∧ P.TlOK (P.wire id id id) ∧ (∃ st : Fin P.n → Fin P.t, ∀ q j, st (P.ps q j) = j) ∧
      N.Rel (N.bits P.w 0) 0 ∧ ¬ N.Rel (N.bits P.w 0) 1 ∧ ∀ ω : N.Om P.w (Fin P.K1 → P.kk), N.Rel (N.bits P.w (N.tab mk 0 ω)) 0 := by
  intro H nr r As gq m
  have s : Shp _ _ _ _ _ H nr _ _ _ _ r As gq _ _ _ := wallet_shape _ m
  intro N mk
  choose u hu using io_onto
  let p := fun n (x : Q) => if h : x ∈ fix Q n then (⟨x, h⟩ : fix Q n) else 0
  have v : ∀ n (f : ℕ → Q) (l : List Q), ∀ i < n, (vec n f ++ l).getD i 0 = f i := fun n f l i a => by simp [vec, List.getD, List.getElem?_append_left, a]
  have n : N.OK (1 / 2 ^ 132) := s.nl id
  refine ⟨s.P (·.getD · 0) (fun m i => u (p 64 (m.getD i 0))) (fun m i => p 16 (m.getD i 0)) (fun m i => p 16 (m.getD i 0)) (fun m => p 64 (m.getLastD 0)), rfl, n,
    s.sp _ _ _ _ _, rfl, x01, fun _ => rfl, fun g i l => ?_, fun g i l => ?_, fun e z a => ⟨?_, fun i l => ?_⟩, hz s.z s.j s.lo, SP.wire_ok,
    ⟨fun x => (finProdFinEquiv.symm x).1, fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)⟩, (NL.rel_zero n _).2 fun _ _ => rfl,
    fun r => one_ne_zero ((NL.rel_zero n _).1 r 0 (by omega)), rel_tab s.z s.hi s.col ((NL.rel_zero n _).2 fun _ _ => rfl)⟩
  · refine (hu _).trans ?_
    rw [← List.append_nil (vec _ _), v _ _ _ i l]; exact congrArg Subtype.val (dif_pos (g i).2)
  · show p 16 (List.getD _ i 0) = _
    rw [← List.append_nil (vec _ _), v _ _ _ i l]; exact dif_pos (g i).2
  · show (p 64 (List.getLastD _ 0) : Q) = z
    rw [List.getLastD_concat]; exact congrArg Subtype.val (dif_pos a)
  · show p 16 (List.getD _ i 0) = _
    rw [v _ _ _ i l]; exact dif_pos (e i).2
#print axioms wallet_instance
end CellTableRel
end TowerProofs
