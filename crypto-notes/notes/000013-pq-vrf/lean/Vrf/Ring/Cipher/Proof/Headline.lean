import Vrf.Ring.Cipher.Statement.Headline
import Vrf.Ring.Cipher.Proof.Code
import Vrf.Ring.Cipher.Proof.SoundAes
import Vrf.Ring.Quantum.Proof.Headline
import Vrf.Ring.Quantum.Proof.HeadlineIdeal
/-! # The headline in the suite Aes -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Vrf.Qrom Vrf.Ideal Vrf.Ring.Setup Fintype
open Vrf.Core (work)
set_option exponentiation.threshold 1100
theorem via_congr {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {r r' : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ x, o x = false → r x = r' x) {p : Prog Q R α} (h : p.Calls o 0) : p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    show r x >>= _ = r' x >>= _
    rw [e x (by simpa using h.1)]
    exact bind_congr fun y => ih y (by simpa using h.2 y)
theorem pr_up {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R) (E' : Env Q' R') (p : Prog Q R Prop) :
    (Core.beside E E').Pr (up p) = E.Pr p := by
  rw [Env.Pr, ← Core.Proof.law_inline, Core.Proof.inline, Env.law_sample_seq, Env.Pr]
  simp only [up, serve_via, serve_call, serve_still, Functor.map_map, id_map', PMF.bind_const]
  exact congrArg (fun q => (E.law q True).toReal) (via_self p)
section
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} (u : S.Outputs ℓ X M) (a : S.Aes X M)
theorem aes_tabled : Quantum.Tabled (Aes.ideal u) all := Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_random _)
  (Core.Proof.whole_beside (Core.Proof.whole_table ..) (Core.Proof.whole_table ..))) _
variable [Fintype X] (W₀ : Ideal.World)
theorem aes_verify (s π) : Law.Calls all ((a.scheme u W₀).Γ.verify s π) (2 * a.calls) :=
  Law.calls_mono (verify_brief W₀ (aes_cost u) s π).2.law (by unfold Aes.calls span; omega)
theorem aes_rare (h) : (Aes.ideal u).Pr (((dead S X M h).via (S.digests ℓ X M).run).via (a.run u)) ≤ S.stuck X M := by
  rw [via_congr (r' := fun y => up ((S.blocks ℓ X M u).run y)) (fun y e => aes_common ?_)
    (quiet_run _ (tag := Vole.Pt.digest) (by rintro ⟨_ | _, _⟩ <;> rfl) Option.isNone (dead_local h))]
  · refine le_trans (le_of_eq ?_) (dead_rare u h)
    have : ∀ p : Prog _ (S.digests ℓ X M).Ans Prop, (p.via fun y => (up ((S.blocks ℓ X M u).run y) : Prog _ (Aes.Ans u) _)) =
        up (p.via (S.blocks ℓ X M u).run) := fun p => by rw [up, via_via]; rfl
    rw [this]
    exact pr_up ..
  · rcases y with _ | _ | ⟨z, _⟩
    exacts [rfl, rfl, by cases z <;> first | rfl | cases e]
end
theorem suiteFacts : SuiteFacts := fun S ℓ X M _ W₀ u =>
  ⟨⟨called_plain .., Quantum.Lifting.tabled_random _ _, called_verify S ℓ X M W₀ u, fun _ => called_read S ℓ X M W₀ u⟩,
    fun a => ⟨via_plain W₀ (aes_cost u), aes_tabled u, aes_verify u a W₀, fun _ => via_read W₀⟩⟩
theorem aes_correct {S : Setup} {ℓ : S.Lanes} {X M : Type} [Fintype X] (W₀) (u : S.Outputs ℓ X M) (a : S.Aes X M) {L : (a.scheme u W₀).Listed}
    (h : S.Sized) (hL : L.ring = (table _ Block S.N).spelled) : L.Correct (Aes.ideal u) S.N (2 ^ 256 * S.stuck X M) :=
  via_correct W₀ hL h (aes_cost u).plain (aes_tabled u) (aes_rare u a)
theorem aesOwned : AesOwned := fun S ℓ X M _ W₀ u a L h hL => ⟨aes_correct W₀ u a h hL,
  fun n b x m c => by
    have := owned_of (via_nonempty W₀ x m c) (via_read W₀ hL) (via_plain W₀ (aes_cost u)) (aes_tabled u) keys_le (aes_verify u a W₀)
      (aesSound S ℓ X M W₀ u a h n b)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this⟩
theorem aesKept_of (hide : AesHides) (sim : AesSimSound) : AesKept := fun S ℓ X M _ W₀ u a B _ μ L h n b k x m c hL path =>
  kept_of (via_nonempty W₀ x m c) (via_read W₀ hL) (via_plain W₀ (aes_cost u)) (aes_tabled u) ((toldLifts S ℓ X M W₀ u).2 a)
    (via_costs W₀ _) path (aes_verify u a W₀) (hide S ℓ X M W₀ u a B μ h.exact h.basis h.loose k) (sim S ℓ X M W₀ u a h n b)
theorem aes_mono (W W' : ℝ) (a : 0 ≤ W) (b : W ≤ W') : aesErr W ≤ aesErr W' := add_le_add (add_le_add (by gcongr)
  (Vole.chainBound_mono a b (by positivity) _)) (Vole.chainBound_mono a b (by positivity) _)
theorem aesQuantumAt_of (hide : AesHides) (sim : AesSimSound) (code : CodeBinds) (fig : CodeHideFigure) : AesQuantumAt :=
    fun s X M _ W₀ u L hL => by
  obtain ⟨sized, narrow, binds, few, -⟩ := code s X M
  obtain ⟨G, O⟩ := aesOwned _ _ X M W₀ u _ L sized hL
  refine ⟨correct_mono G (salted_gap ..), fun x m path => ?_⟩
  have O := O narrow binds x m (show 0 < 2 ^ 32 by norm_num)
  have K := aesKept_of hide sim _ _ X M W₀ u _ _ 3 L sized narrow binds (Code.Counting.codeCounts s X M) x m (show 0 < 2 ^ 32 by norm_num) hL path
  have e : (card (BitVec 108) : ℝ) = 2 ^ 108 := by rw [Code.Counting.card_bv]; norm_num
  simp only [e] at K
  have few' : ((Code.aes s X M).calls + (Code.salted s).nv X M : ℝ) ≤ 2 ^ 21 := by exact_mod_cast few.le
  have few₂ : (Code.aes s X M).calls ≤ 2 ^ 21 := by omega
  clear few
  have v0 : (0 : ℝ) ≤ (Code.salted s).nv X M := Nat.cast_nonneg _
  generalize ((Code.salted s).nv X M : ℝ) = v at O few' v0
  generalize (Code.aes s X M).calls = c at O K few₂ few'
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have mono := aes_mono
  clear narrow binds sized e G
  constructor
  · rintro rfl
    refine brief_of (z₀ := fun W => 5 * √(W / 2 ^ 128) + 1 / 2 ^ 42) O K le_rfl (by norm_num) (by omega)
      (fun q d h => (sim_mono mono (by push_cast; nlinarith)).1) (fun q d h => (sim_mono mono (by push_cast; nlinarith)).2)
      (fun q d h h' l => ((fig X M _ (work_nonneg ..)).2.1 _ le_rfl).trans ?_) fun W W0 => ?_
    · have l' : work q d h' ≤ work q d (h + (2 ^ 22 : ℕ)) := work_le (by exact_mod_cast l)
      simpa using root_mono l' 0 5 0
    · have : (1 : ℝ) / 2 ^ 42 + 3 / 2 ^ 97 ≤ 1 / 2 ^ 41 := by norm_num
      have := Real.sqrt_nonneg (W / 2 ^ 128)
      linarith
  · rintro rfl n hn
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    refine brief_of (z₀ := fun W => (3 + 2 * √n) * √(W / 2 ^ 128) + 1 / 2 ^ 63) O K (hn.trans (by norm_num)) (by omega) (by omega)
      (fun q d h => (sim_mono mono (by push_cast; nlinarith)).1) (fun q d h => (sim_mono mono (by push_cast; nlinarith)).2)
      (fun q d h h' l => ((fig X M _ (work_nonneg ..)).2.2 n hn).trans ?_) fun W W0 => ?_
    · have l' : work q d h' ≤ work q d (h + (2 ^ 22 : ℕ)) := work_le (by exact_mod_cast l)
      exact add_le_add (root_mono l' n 3 2) le_rfl
    · have : (1 : ℝ) / 2 ^ 63 + 3 / 2 ^ 97 ≤ 1 / 2 ^ 62 := by norm_num
      have := Real.sqrt_nonneg (W / 2 ^ 128)
      linarith
theorem joinedIdeal : JoinedIdeal := fun S ℓ X M _ u =>
  ⟨fun L => joined_of L rfl (Quantum.Lifting.tabled_random _ _), fun _ L => joined_of L rfl (aes_tabled u)⟩
end Vrf.Ring.QHonest
