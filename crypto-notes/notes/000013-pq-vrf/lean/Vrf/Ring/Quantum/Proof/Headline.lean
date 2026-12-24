import Vrf.Ring.Quantum.Proof.HeadlineRouted
import Vrf.Ring.Quantum.Proof.Hide.Top
import Vrf.Ring.Cipher.Statement.Sound
/-! # The headline on hashed trees -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Vrf.Qrom Vrf.Ideal Vrf.Ring.Setup Fintype
open Vrf.Core (work)
set_option exponentiation.threshold 1100
theorem keys_le {W : Ideal.World} {N : ℕ} {ring : List Block → Option (Fin N → Block)} :
    ∀ l, ∀ g ∈ ring l, ((table W Block N).keys g).length ≤ N := fun _ _ _ => List.length_ofFn.le
section
variable (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
theorem called_verify (s π) : Law.Calls all ((S.called ℓ X M W₀ u).Γ.verify s π) (2 * S.calls X M) :=
  Law.calls_mono (verify_brief W₀ (run_cost u) s π).2.law (by unfold Setup.calls; omega)
theorem called_plain : (S.called ℓ X M W₀ u).Plain :=
  let p := via_plain W₀ (run_cost u); ⟨p.F, p.root, p.inst, p.wit, p.verify⟩
theorem called_read {L : (S.called ℓ X M W₀ u).Listed} (hL : L.ring = (table _ Block S.N).spelled) : L.Read :=
  let r := via_read (run := (S.blocks ℓ X M u).run) W₀ (L := L) hL; ⟨r.closed, r.one⟩
theorem called_correct {L : (S.called ℓ X M W₀ u).Listed} (h : S.Sized) (hL : L.ring = (table _ Block S.N).spelled) :
    L.Correct (.random (S.called ℓ X M W₀ u).ν) S.N (2 ^ 256 * S.stuck X M) :=
  via_correct (run := (S.blocks ℓ X M u).run) W₀ (L := L) hL h (run_plain u) (Quantum.Lifting.tabled_random _ _) (dead_rare u)
end
theorem calledQuantum_of (sim : CalledSimSound) : CalledQuantum := fun S ℓ X M _ W₀ u L h x m c hL path => by
  have ne := via_nonempty (run := (S.blocks ℓ X M u).run) W₀ x m c
  have tb := Quantum.Lifting.tabled_random (S.called ℓ X M W₀ u).ν all
  refine ⟨?_, kept_of ne (called_read S ℓ X M W₀ u hL) (called_plain ..) tb (toldLifts S ℓ X M W₀ u).1 ?_ path (called_verify S ℓ X M W₀ u)
    (calledHidesAt S ℓ X M W₀ u h) (sim S ℓ X M W₀ u h), called_correct S ℓ X M W₀ u h hL⟩
  · have := owned_of ne (called_read S ℓ X M W₀ u hL) (called_plain ..) tb keys_le (called_verify S ℓ X M W₀ u) (calledSound S ℓ X M W₀ u h).1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this; exact this
  · let c := S.coded_costs ℓ X M W₀ all; exact ⟨c.F, c.inst, c.wit, c.root⟩
theorem salted_stuck (s : ℕ) (X M : Type) : (Code.salted s).stuck X M ≤ 1 / 2 ^ 1000 := (Setup.miss_eq ..).trans_le Code.miss
theorem salted_gap (s : ℕ) (X M : Type) : 2 ^ 256 * (Code.salted s).stuck X M ≤ 1 / 2 ^ 744 :=
  (mul_le_mul_of_nonneg_left (salted_stuck s X M) (by positivity)).trans (by norm_num)
theorem sim_mono {e : ℝ → ℝ} (he : ∀ W W', 0 ≤ W → W ≤ W' → e W ≤ e W') {q d a b : ℝ} (h : a ≤ b) :
    e (work q d a) ≤ e (work q d b) + work q d b ^ 2 / 2 ^ 256 ∧
    e (work q d a) + work q d a ^ 2 / 2 ^ 256 ≤ e (work q d b) + work q d b ^ 2 / 2 ^ 256 := by
  have l := work_le (q := q) (d := d) h
  have := he _ _ (work_nonneg ..) l
  have := work_nonneg q d a
  exact ⟨le_add_of_le_of_nonneg ‹_› (by positivity), by gcongr⟩
theorem root_mono {W W' : ℝ} (l : W ≤ W') (n a b : ℕ) : (a + b * √n) * √(W / 2 ^ 128) ≤ (a + b * √n) * √(W' / 2 ^ 128) := by gcongr
theorem correct_mono {X M : Type} [Fintype X] {W₀} {C : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block} {L : C.Listed} {E₀ N η η'}
    (h : L.Correct E₀ N η) (l : η ≤ η') : L.Correct E₀ N η' := fun Y _ _ U A r => (h Y U A r).trans l
theorem calledQuantumAt_of (sim : CalledSimSound) (code : CodeBinds) : CalledQuantumAt := fun s X M _ W₀ u L x m hL path => by
  obtain ⟨sized, -, -, -, few⟩ := code s X M
  obtain ⟨O, K, G⟩ := calledQuantum_of sim _ _ X M W₀ u L sized x m (show 0 < 2 ^ 32 by norm_num) hL path
  have nv : ((Code.salted s).nv X M : ℝ) ≤ (Code.salted s).calls X M := by unfold Setup.calls; push_cast; linarith
  have few' : ((Code.salted s).calls X M : ℝ) ≤ 2 ^ 17 := by exact_mod_cast few.le
  have st := salted_stuck s X M
  have sent : (card (Code.salted s).z.Sent : ℝ) = 2 ^ s := by
    rw [show card (Code.salted s).z.Sent = 2 ^ s by convert Code.card_bits s]; simp
  simp only [sent] at K
  generalize ((Code.salted s).nv X M : ℝ) = v at O nv
  generalize (Code.salted s).stuck X M = t at K st
  generalize (Code.salted s).calls X M = c at O K nv few few'
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have mono := fun W W' (a : 0 ≤ W) (b : W ≤ W') => soundErr_mono a b 13
  refine ⟨correct_mono G (salted_gap ..), ?_, ?_⟩
  · rintro rfl
    refine brief_of (z₀ := fun W => 3 * √(W / 2 ^ 128) + √W / 2 ^ 93 + 1 / 2 ^ 63 + 1 / 2 ^ 936) O K le_rfl (by norm_num) (by omega)
      (fun q d h => (sim_mono mono (by push_cast; nlinarith)).1) (fun q d h => (sim_mono mono (by push_cast; nlinarith)).2)
      (fun q d h h' l => ?_) fun W W0 => ?_
    · have l' : work q d h' ≤ work q d (h + (2 ^ 18 : ℕ)) := work_le (by exact_mod_cast l)
      have := (prefixFigures (work q d h') (2 ^ 64 : ℕ) (work_nonneg ..) (by positivity)).1 (by norm_num)
      have a : √(work q d h' / 2 ^ 128) ≤ √(work q d (h + (2 ^ 18 : ℕ)) / 2 ^ 128) := by gcongr
      have b : √(work q d h') / 2 ^ 93 ≤ √(work q d (h + (2 ^ 18 : ℕ))) / 2 ^ 93 := by gcongr
      have e : ((2 ^ 64 : ℕ) : ℝ) * t ≤ 1 / 2 ^ 936 := (mul_le_mul_of_nonneg_left st (by positivity)).trans (by norm_num)
      linarith
    · have : √W / 2 ^ 93 ≤ √(W / 2 ^ 128) / 2 := by
        rw [Real.sqrt_div W0, show (2 : ℝ) ^ 128 = (2 ^ 64) ^ 2 by norm_num, Real.sqrt_sq (by positivity), div_div]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg W) (by positivity) (by norm_num)
      have : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 936 + 3 / 2 ^ 97 ≤ 1 / 2 ^ 62 := by norm_num
      linarith
  · rintro rfl n hn
    have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    refine brief_of (z₀ := fun W => (1 + 3 * √n) * √(W / 2 ^ 128) + 2 * n ^ 2 / 2 ^ 128 + 1 / 2 ^ 936) O K hn (by omega) (by omega)
      (fun q d h => (sim_mono mono (by push_cast; nlinarith)).1) (fun q d h => (sim_mono mono (by push_cast; nlinarith)).2)
      (fun q d h h' l => ?_) fun W W0 => ?_
    · have l' : work q d h' ≤ work q d (h + (2 ^ 18 : ℕ)) := work_le (by exact_mod_cast l)
      have w0 := work_nonneg (q : ℝ) d h'
      have := (prefixFigures (work q d h') n w0 n0).2.1
      rw [show work q d h' * n / 2 ^ 128 = n * (work q d h' / 2 ^ 128) by ring, Real.sqrt_mul n0] at this
      have a : (1 + 3 * √n) * √(work q d h' / 2 ^ 128) ≤ (1 + 3 * √n) * √(work q d (h + (2 ^ 18 : ℕ)) / 2 ^ 128) :=
        by simpa using root_mono l' n 1 3
      have e : n * t ≤ 1 / 2 ^ 936 := (mul_le_mul_of_nonneg_left st n0).trans ((mul_le_mul_of_nonneg_right n' (by positivity)).trans (by norm_num))
      linarith
    · have : (1 : ℝ) / 2 ^ 936 + 3 / 2 ^ 97 ≤ 1 / 2 ^ 95 := by norm_num
      have := Real.sqrt_nonneg (W / 2 ^ 128)
      linarith
end Vrf.Ring.QHonest
