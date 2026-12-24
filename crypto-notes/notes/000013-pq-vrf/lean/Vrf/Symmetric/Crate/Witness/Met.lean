import Vrf.Symmetric.Crate.Main
import Vrf.Symmetric.Crate.Proof.IdealFigure
import Vrf.Symmetric.Ideal.Witness.Met
/-! # The premises hold together for testers and for attackers that call the permutation -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Quantum Fintype _root_.Vrf.Symmetric.Ideal.Witness
section
variable {I Q : Type} {R : Q → Type} (c : I → Fin 2 → Q) (y : ∀ k i, R (c k i) → Dg) (m : Q)
abbrev slot : Regs := { X := Fin 2, V := Dg, W := Unit, K := 1 }
/-- The two inputs, with the amplitudes 3/5 and 4/5. -/
def spread : slot.Basis → ℂ := fun z => if z = (0, 0, ()) then 3 / 5 else if z = (1, 0, ()) then 4 / 5 else 0
/-- One slot in this state, whose layer makes the call c at the input register, and then the message m. The verdict is fixed. -/
def probe : Attacker I Q R Prop :=
  ⟨slot, spread, fun k => .layer {0} (fun i => .ask (c k i) fun r => .ret (y k i r)) (.ask m fun _ => .ret True)⟩
theorem probe_fits {o o' : Q → Bool} (h : ∀ k i, o (c k i)) (h' : o m = false) :
    (probe c y m).Caps o 1 1 1 0 ∧ ∀ k, Law.Calls o' ((probe c y m).tree k).skel 1 := by
  refine ⟨⟨?_, fun k => ⟨fun i => ⟨h k i, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, (congrArg Bool.toNat h').le, fun _ => trivial⟩⟩,
    fun k => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
  have ne : ((0, 0, ()) : slot.Basis) ≠ (1, 0, ()) := fun e => absurd (congrFun (congrArg Prod.fst e) 0) (by decide)
  rw [probe, Quantum.mass, Finset.sum_eq_add _ _ ne (fun b _ h => by simp [spread, h.1, h.2]) (by simp) (by simp)]
  simp only [spread, if_true, if_neg ne.symm]; norm_num
end
variable (u : Setting)
/-- The layer hashes one of two values under H′, or calls the permutation in one of the two directions. -/
def foe : Foe In32 u := probe (fun k i => .inl (.inr ((k 0, 0), fun _ _ => i))) (fun _ _ => id) (.inr (.act (.prove 0 (0 : In32) ())))
def tester : QuantumTester In32 u := probe (fun k i => .inl (.inr ((k 0, 0), fun _ _ => i))) (fun _ _ => id) (.inr (.inr (0, (0 : In32))))
def caller : Caller' In32 u := probe (fun _ i => .inr (i = 0, 0)) (fun _ _ y j => y 0 j.val) (.inl (.inr (.act (.prove 0 (0 : In32) ()))))
/-- At each set of the crate on bytes, on inputs of 32 bytes, with one query in one layer and one request or challenge. The work
meets the premises of CrateIdeal. -/
def QuantumMeets : Prop := ∀ s : Coded.Size, let u := Coded.setting s; let q : ℕ := 1; let d : ℕ := 1; let h : ℕ := 0; let n : ℕ := 1
  let W := idealWork In32 u q d h n
  u.Crate ∧ u.Wired ∧ Finite (Pt (params In32 u)) ∧ Finite (St In32) ∧ card In32 ≤ 2 ^ 256 ∧
  ((foe u).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((foe u).tree k).skel n) ∧
  ((tester u).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((tester u).tree k).skel n) ∧
  ((caller u).Caps (Sum.elim Sum.isLeft Qrom.all) 1 q d h ∧ ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((caller u).tree k).skel n) ∧
  W ≤ 2 ^ 122 ∧ (4 * d + 1) * W ≤ 2 ^ 117 ∧ (4 * d + 1) * W ≤ 2 ^ 115
theorem quantumMeets : QuantumMeets := fun s => by
  intro u q d h n W
  have e : Finite (St In32) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have w : W ≤ 2 ^ 64 := work_small (by norm_num [q, d, n]) (by
    have := crate_calls In32 u (Coded.setting_crate s)
    exact_mod_cast (show h + 1280 + n * (2 * nvHide (params In32 u)) ≤ 2 ^ 40 by omega))
  have v : (4 * d + 1 : ℝ) * W ≤ 5 * 2 ^ 64 := by rw [show (4 * d + 1 : ℝ) = 5 by norm_num [d]]; gcongr
  exact ⟨Coded.setting_crate s, Coded.setting_wired s, finite_pt _, e, by simp, probe_fits _ _ _ (fun _ _ => rfl) rfl,
    probe_fits _ _ _ (fun _ _ => rfl) rfl, probe_fits _ _ _ (fun _ _ => rfl) rfl, w.trans (by norm_num), v.trans (by norm_num), v.trans (by norm_num)⟩
/-- The oracles of the crate have a table of answers. -/
theorem tables_met (s : Coded.Size) : Nonempty ((c : Oracle In32 (Coded.setting s)) → Oracles In32 (Coded.setting s) c) :=
  let E := aesWorld In32 (Coded.setting s); let ⟨t, _⟩ := E.start.support_nonempty
  ⟨fun c => (E.answer c t).support_nonempty.some.1⟩
/-! The theorems apply to these attackers. -/
example (s : Coded.Size) : True := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k⟩ := quantumMeets s
  have := Fintype.ofFinite (Pt (params In32 (Coded.setting s))); have := Fintype.ofFinite (St In32)
  have := Crate.Main.crateQuantum In32 _ 2 _ _ _ _ _ a b two_pos f.1 f.2
  have := Crate.Main.crateTester In32 _ 2 _ _ _ _ _ a b two_pos g.1 g.2
  have := crateLands In32 _ 2 _ _ _ _ _ a b two_pos h.1 h.2
  have := Crate.Main.predictorLifts In32 _ 2 _ _ _ _ _ a b two_pos f.1 f.2
  have := crateIdeal In32 _ 2 _ _ _ _ _ a b two_pos h.1 h.2 rfl (by simp) (64, 34) (by simp) (by norm_num) i
  have := And.intro (this.2.1 j (by norm_num)) (this.2.2 k (by norm_num))
  trivial
end Vrf.Symmetric.AsconVrf
