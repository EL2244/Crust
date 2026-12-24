import Vrf.Vole.AesHide.Proof.Quantum.Sim
import Vrf.Vole.AesHide.Proof.Quantum.Digests
import Vrf.Vole.AesHide.Proof.Quantum.Slots
import Vrf.Vole.AesHide.Proof.Quantum.Ends
import Vrf.Vole.AesHide.Proof.Quantum.UnveilTop
/-! # From the steps to the claim -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
variable {P : Params} {G α : Type} {RG : G → Type} [Fintype (Pt P)]

theorem pr_fixed (side : Qrom.Table RG) (p : World RG (V P) Prop) :
    (Env.fixed side).Pr (selfDrawn p) = (mean (μ P) fun ω => mean (fixed (Math.join side (tab ω)) p) ind).toReal := by
  rw [Math.fixed_pr, ← mean_ind_true, fixed_tabled, mean_bind]
theorem crowd_eq (k : ℕ) (ν n : ℕ) : (Fintype.card Blk : ℝ≥0∞) * (n.choose (ν + 1) * ((k : ℝ≥0∞) / 2 ^ 128) ^ (ν + 1)) =
    .ofReal (n.choose (ν + 1) * k ^ (ν + 1) / (2 ^ 128) ^ ν) := by
  have x : (2 ^ 128 : ℝ≥0∞) ≠ 0 := by positivity
  have y : (2 ^ 128 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have e : (2 ^ 128 : ℝ≥0∞) = .ofReal (2 ^ 128) := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [card_blk, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (by positivity) ν, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← e]
  generalize (2 ^ 128 : ℝ≥0∞) = X at x y
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, pow_succ X⁻¹]
  calc _ = (n.choose (ν + 1) * (k : ℝ≥0∞) ^ (ν + 1) * X⁻¹ ^ ν) * (X * X⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel x y, mul_one]
variable {side : Qrom.Table RG} {wit : Wits (S := P.S) P.R RG} {ν n : ℕ}
theorem sim_gap (hw : ∀ s, NoDraw (wit s)) (hν : 0 < ν) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop)
    (hn : Law.Calls requested p n) :
    |wins side tab (serving (witOf side wit) final₀) p - (Env.fixed side).Pr (selfDrawn ((simulate ν p).via (replies wit)))| ≤
      crowd P ν n + n.choose (ν + 1) / (2 ^ 128) ^ ν := by
  have c : 0 ≤ crowd P ν n := by unfold crowd; positivity
  have full (g : Ω P) : mean (lawWith (stand side tab shownOf (lastDesk side wit)) p ([], g)) (fun r => ind (Shelf.Full ν r.2.1)) ≤
      .ofReal (crowd P ν n + n.choose (ν + 1) / (2 ^ 128) ^ ν) := by
    refine (mean_mono _ fun r _ => ind_or_le _ _).trans ((mean_add ..).le.trans ?_)
    rw [ENNReal.ofReal_add c (by positivity)]
    refine add_le_add ((throng_le (K := lastDesk side wit) (fun a k => ∃ y ∈ a.2, ∃ j, y.m.key j = k) ν key_rare p hn g).trans_eq (crowd_eq ..))
      ((throng_le (K := lastDesk side wit) (fun a k => ∃ y ∈ a.2, y.tag = k) ν tag_rare p hn g).trans_eq ?_)
    simpa using crowd_eq 1 ν n
  rw [pr_fixed, wins, ← lastDesk_eq, ← ENNReal.toReal_ofReal (add_nonneg c (by positivity)), ← mean_bind]
  have := Late.gap_le (played side tab id (fun s u => (lastDesk side wit s u).map fun r => (shownOf r.1, r.2)) p)
    (((μ P).bind fun ω => fixed (Math.join side (tab ω)) ((simulate ν p).via (replies wit))).map (·, ())) ENNReal.ofReal_ne_top
    (e := .ofReal (crowd P ν n + n.choose (ν + 1) / (2 ^ 128) ^ ν)) fun out => by
      rw [mean_map, mean_bind, played, mean_bind, ← mean_add_const]
      exact mean_mono _ fun g _ => (sim_until hw hν g p out).trans (add_le_add (forget p g fun a => ind (out a)).le (full g))
  rwa [mean_map] at this
theorem quantumHides : QuantumHides := by
  intro P _ _ ν G RG _ E wit p j q d h n ok ex gr hν hE hw off hp 𝓔
  have key (side : Qrom.Table RG) : |(Env.fixed side).Pr (selfDrawn ((veiled p).via (proving wit (ops P).prove))) -
      (Env.fixed side).Pr (selfDrawn ((simulate ν p).via (replies wit)))| ≤
      quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ)) := by
    have va : ∀ s, ∀ w ∈ witOf side wit s, P.R.Holds (say s) w ∧ w ∘ .inl ≠ 0 ∧ w ∘ .inl ≠ num 1 := fun s w hs => by
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact ⟨(val_leaves side (hw s).2 x hx).1, val_leaves side (off s) x hx⟩
    have a := abs_le.1 (digests Moves.step P G RG side _ p j q d h n ok ex gr va hp)
    have b := abs_le.1 (slots P G RG side _ p j q d h n ok ex gr va hp)
    have c := abs_le.1 (ends' Moves.close P G RG side _ p j q d h n ok ex gr va hp)
    have e := abs_le.1 (sim_gap (side := side) (fun s => (hw s).1) hν p (n := n) (by convert hp.2 using 2 with c; cases c <;> rfl))
    rw [pr_fixed, veiled_eq side fun s => (hw s).1, quantumErr, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2]
  rw [pr_tabled, pr_tabled]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).1).trans_eq (by rw [one_mul])
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).2).trans_eq (by rw [one_mul])
theorem veilRemoved : Unveils ∧ Measures ∧ Damps := ⟨unveils quantumHides, measures quantumHides, damps quantumHides⟩
end Vrf.Vole.Cipher
