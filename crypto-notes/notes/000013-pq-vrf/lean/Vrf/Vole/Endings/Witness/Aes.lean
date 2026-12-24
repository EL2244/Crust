import Vrf.Vole.AesHide.Main
import Vrf.Vole.AesHide.Witness.Premises
import Vrf.Vole.CipherSound.Main
import Vrf.Vole.Aes.Main
import Vrf.Vole.Endings.Complete
import Vrf.Vole.Complete.Main
/-! # AES trees at degree 2: an instance, and a pin -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype Nizk Polynomial
attribute [local irreducible] List.finRange

/-- A witness of 256 bits. One statement asks for a product of two bits, the other for 1 = 0. -/
@[reducible] def gateAt (τ b c : ℕ) : Params :=
  { sample' τ b c with
    tl := 128, dm := 0, nq := 1, nh := 0, thr := 2 ^ (b - 64) / 2, St := Bool, high := fun _ _ _ => 0, shown := fun _ => (),
    quad := fun s _ x => if s then 1 else x (.inr 0) + x (.inl 0) * x (.inl 1) }
/-- 8 trees, 110 bits and commitments of 17 bytes. -/
abbrev gate := gateAt 8 110 136
theorem gate_ok : gate.Ok ∧ gate.R.Graded 1 :=
  have k := (premises_at 8 110 136 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  ⟨⟨k.trees, k.depth, k.lead, by decide, k.short, k.eno, k.few, k.sno, k.lane, by decide⟩, fun s _ _ w v => by
    cases s
    exacts [quad_deg (.inl (.inr 0)) (.inl (.inl 0)) (.inl (.inl 1)) w v, ⟨1, by simp, fun _ => eval_one.symm⟩], fun _ _ _ k => k.elim0⟩
/-- One statement is true and one is false, and the proof with no third hash is sound, hiding and complete. -/
theorem gate_holds {ε : ℝ} (D : gate.R.Doom ε) : (True' (P := gate) false 0 ∧ D.False true () ()) ∧
    (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv gate + 13
      (opsTwo gate).cheats (ideal gate) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
    (∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : AdvTwo gate RG Prop) (q : ℕ), B.Fits q (2 ^ 64) → q ≤ 2 ^ 126 →
      (systemTwo (padded gate) 4).slack (Core.beside E (ideal gate)) (waryTwo B) ≤ (2 * q / 2 ^ 128) ^ 2 + 2 ^ (-35 : ℝ)) ∧
    (opsTwo gate).Accepts := by
  obtain ⟨ex, -, ch, -⟩ := Crt.exact_sets (8, 110) (by decide)
  have ch {i : Fintype gate.G.Chal} : @card _ i = 2 ^ 110 := (@Nat.card_eq_fintype_card _ i).symm.trans ch
  have few : (Set.range gate.quad).ncard ≤ 2 := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have lists : Real.logb 2 (Set.range gate.quad).ncard ≤ 2 ^ 50 := by
    generalize (Set.range gate.quad).ncard = m at few
    interval_cases m <;> norm_num
  have k (τ b c) : keys (gateAt τ b c) = ∑ i : Fin τ, (Crt.depth τ b i - 1 + (c + 128 + 4 * (Crt.depth τ b i - 1 + 1) + 127) / 128 + 1) + 624 := by
    rw [keys, card_E]; rfl
  have n (τ b c) : nvHide (gateAt τ b c) = ∑ i : Fin τ, 2 ^ (Crt.depth τ b i - 1 + 2) *
      ((c + 128 + 4 * (Crt.depth τ b i - 1 + 1) + 127) / 128 + 2) + 4 * 312 + 4 * (128 + 128 + 0 + 1) + 0 + keys (gateAt τ b c) + 16 := by rw [nvHide, card_E]; rfl
  refine ⟨⟨fun _ => ⟨fun _ => ?_, fun _ _ k => k.elim0⟩, fun _ _ => .inl ⟨(0 : Fin 1), (one_ne_zero : (1 : Math.Gf 128) ≠ 0)⟩⟩,
    (soundTwoAt gate ε 126.3 D rfl rfl ⟨gate_ok.1, ex.inj, gate_ok.2, by decide, Set.finite_range _, lists⟩ (by norm_num)
      (Aes.sets (8, 110) (by decide) _ ⟨rfl, by decide⟩ _ le_rfl) (le_of_le_of_eq (by decide) ch.symm)).1,
    fun G RG E B q f hq => ((hidesTwo gate 2 rfl rfl inferInstance inferInstance inferInstance gate_ok.1 ex gate_ok.2 two_pos
      G RG E B q _ f).2).trans (level₂ gate q (by rw [k]; decide +kernel) (by rw [n, k]; decide +kernel) (le_of_le_of_eq (by decide) ch.symm) (by decide) (by decide) hq),
    cipherTwoAccepts gate rfl rfl ex gate_ok.2⟩
  show algebraMap F2 (Math.Gf 128) 0 + algebraMap F2 _ 0 * algebraMap F2 _ 0 = 0
  simp
/-- There an honest proof is missing or refused with chance at most 2^-1044. -/
theorem gate_complete (F once t) (Q RQ E B) : ((opsTwo gate).system F (Outer.leak _) once t).incomplete
    (Core.beside (Q := Q) (R := RQ) E (ideal gate)) B ≤ 1 / 2 ^ 1044 :=
  have k := Crt.exact_sets (8, 110) (by decide)
  (cipherTwoComplete gate _ _ _ _ F once t rfl rfl k.1 gate_ok.2 (fun _ _ h y hy => by cases (PMF.mem_support_pure_iff _ _).1 hy; exact h)
    ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩ (by decide) Q RQ E B).trans
    (cipherFigure gate 110 2 (by omega) (by omega) (by omega) (by omega) k.2.2.1 rfl)
/-- The verifier at degree 2 never calls the third hash, and the plain one does. -/
theorem pin_two (P : Params) (g s σ f q) : (∀ π, ∀ e ∈ trace g ((chainTwo P).replay s σ f q π), third e.1 = false) ∧
    ∀ π, ∃ e ∈ trace g ((chain P).replay s σ f q π), third e.1 = true := by
  refine ⟨fun π => unmarked_trace g (Cost.mono (a := card (Fin 8) * 0 + 0 + (4 * (128 + P.tl + P.dm + P.nq) * 0 + (0 + 0)))
    (.bind (quiet_first s σ f π.m0) fun _ => .bind (cost_one loose _) fun _ => .bind (.call _ le_rfl) fun _ => .pure _ _)
    (by simp)).2.law, fun π => ?_⟩
  simp only [Chain.replay, trace_bind]
  exact ⟨_, by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.head _))))), rfl⟩
end Vrf.Vole.Cipher
