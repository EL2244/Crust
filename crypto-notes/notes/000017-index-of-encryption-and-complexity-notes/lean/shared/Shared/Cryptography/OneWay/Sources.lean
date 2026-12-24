import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.OneWay.Determined
import Shared.Cryptography.OneWay.Existence
import Shared.Cryptography.OneWay.FarApart

/-! # One-way functions from secrets that are hidden only computationally -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

/-- A list of functions on independent inputs is at least as hard to invert as any one of them. -/
theorem OneWay.of_component {ι X Y : Type} [Finite ι] [Bits X] [Bits Y] [Finite X] [Nonempty X] {f : ι → X → Y} {S : ℕ}
    {ε : ℝ} (i : ι) (h : OneWay (f i) S ε) : OneWay (fun (x : ι → X) j => f j (x j)) S ε := fun A hA => by
  classical
  rw [unif_fun, Law.pr_pi_update _ i]
  refine Law.ex_le_const _ fun rest => (Law.pr_mono _ fun x e => ?_).trans
    (h (fun y => A (Function.update (fun j => f j (rest j)) i y) i) ((IsProj.apply i).comp_circ (hA.comp_proj (by fun_prop))))
  have same : (fun j => f j (Function.update rest i x j)) = Function.update (fun j => f j (rest j)) i (f i x) :=
    funext fun j => Function.apply_update f rest i x j
  simpa only [same, Function.update_self] using congrFun e i

namespace OneWayFunctionExists
variable {L : Level} [L.IsStandard] {B Y : ℕ → Type} [∀ n, Coded (B n)] [∀ n, Bits (B n)] [∀ n, Coded (Idx (B n))]
  [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Faithful (Y n)] {q : ℕ → ℕ}

/-- **Impagliazzo and Luby.** A view and a secret can be sampled together. With unbounded time the secret is found from the
view with noticeable probability, but not by small circuits. -/
theorem of_unpredictable {μ : ∀ n, Law (Y n × B n)} (hμ : Samplable μ) (hq : PolyBounded q)
    (determined : ∀ᶠ n in atTop, 0 < q n ∧ ∃ d : Y n → B n, 1 / q n ≤ (μ n).pr fun p => d p.1 = p.2)
    (hard : L fun n => Unpredictable (μ n)) (hY : PSpace enc Y := by ptime) (hB : PSpace enc B := by ptime) :
    OneWayFunctionExists L := by
  obtain ⟨r, g, hr, hg, eq⟩ := hμ
  obtain rfl := funext eq
  rw [polyTime_iff_ptime] at hr
  obtain ⟨s, hs, circ⟩ := Efficient.polySize (f := fun n ρ => (g n ρ).2) (by efficient [hg.call]) (.cube hr) hB
  obtain ⟨N, hN, room⟩ : ∃ N : ℕ → ℕ, PTime enc N ∧ ∀ n, r n + 1 + (Nat.log 2 (q n) + 4) ≤ N n :=
    let ⟨c, hc⟩ := ((polyBounded_of_pbound hr.pbound).add (.const 1)).add ((hq.log 2).add (.const 4))
    ⟨fun n => n ^ c + c, by ptime, hc⟩
  have weak : PolyBounded fun n => 4 * q n * (N n + 1) :=
    ((PolyBounded.const 4).mul hq).mul ((polyBounded_of_pbound hN.pbound).add (.const 1))
  refine of_weak (f := fun n (w : Fin (N n + 1) → (Fin (N n) → Str (r n)) × Str (r n)) i =>
    withHash (fun ρ => (g n ρ).1) i.val (w i)) (by unfold withHash entriesBefore; efficient [hg.call]) weak
    (determined.mono fun n h => by have := h.1; positivity) (Level.of_reduces hard ?_)
  refine .of_size_and_loss (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε) (fun n S => s n + S)
    (fun n _ => 4 * q n * (N n + 1) * (2 * (q n * 16) ^ 2)) ?_ fun n S hn hS =>
      ((hs.comp hn).add hS).add ((weak.mul ((PolyBounded.const 2).mul ((hq.mul (.const 16)).pow 2))).comp hn)
  filter_upwards [determined] with n ⟨pos, d, hd⟩ S _ ε hε small h
  have lower : (q n : ℝ) * 8 ≤ 2 ^ (Nat.log 2 (q n) + 4) := by
    exact_mod_cast (Nat.mul_le_mul_right 8 (Nat.lt_pow_succ_log_self one_lt_two (q n)).le).trans (pow_add 2 _ 3).ge
  have upper : 2 ^ (Nat.log 2 (q n) + 4) ≤ (q n : ℝ) * 16 := by
    exact_mod_cast (pow_add 2 _ 4).trans_le (Nat.mul_le_mul_right 16 (Nat.pow_log_le_self 2 pos.ne'))
  obtain ⟨i, hi⟩ := Unpredictable.exists_weak (f := fun ρ => (g n ρ).1) (b := fun ρ => (g n ρ).2)
    (η := 1 / (4 * q n * (N n + 1) : ℕ)) h (circ n) (room n) d <|
    calc _ ≤ (2 / (q n * 8) : ℝ) + (N n + 1) * (1 / (4 * q n * (N n + 1) : ℕ) + 2 * (q n * 16) ^ 2 * ε) := by gcongr
      _ = (2 + (4 * q n * (N n + 1) * (2 * (q n * 16) ^ 2) : ℕ) * ε) / 4 * (1 / q n) := by push_cast; field_simp; ring
      _ < 1 * (1 / q n : ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ _ := (one_mul _).trans_le hd
  exact OneWay.of_component (f := fun i : Fin (N n + 1) => withHash (fun ρ => (g n ρ).1) i.val) i hi

/-- **Goldreich.** Two samplable ensembles are noticeably far apart, and yet indistinguishable. -/
theorem of_far {μ ν : ∀ n, Law (Y n)} (hμ : Samplable μ) (hν : Samplable ν) (hq : PolyBounded q)
    (far : ∀ᶠ n in atTop, 0 < q n ∧ 1 / q n ≤ statDist (μ n) (ν n)) (hidden : L fun n S ε => μ n ≈[S, ε] ν n)
    (hY : PSpace enc Y := by ptime) : OneWayFunctionExists L := by
  obtain ⟨t, ht, enough⟩ : ∃ t : ℕ → ℕ, PTime enc t ∧ ∀ n, 8 * n * q n ^ 2 + 1 ≤ t n :=
    let ⟨c, hc⟩ : PolyBounded fun n => 8 * n * q n ^ 2 + 1 := by fun_prop
    ⟨fun n => n ^ c + c, by ptime, hc⟩
  refine of_unpredictable (μ := fun n => spelledOut (μ n) (ν n) n (t n)) (by unfold spelledOut; efficient [hμ.call, hν.call])
    (.const 2) (far.mono fun n ⟨pos, far⟩ => ⟨two_pos, ?_⟩) ?_
  · have t0 : 0 < t n := (Nat.succ_pos _).trans_le (enough n)
    refine (exists_reads_spelledOut (n := n) (by positivity) far t0).imp fun d hd => le_trans ?_ hd
    have : (8 * n * q n ^ 2 / t n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le (enough n)) (by positivity)
    rw [show (n * (4 / (t n * (1 / q n) ^ 2)) : ℝ) = 8 * n * q n ^ 2 / t n / 2 by field_simp; ring, Nat.cast_ofNat]
    linarith
  · have tiny : L fun n _ ε => 1 / 2 ^ n ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
    refine Level.of_reduces (Level.and hidden tiny (monotonic_indist μ ν) (monotonic_le _))
      (.linear ((monotonic_indist μ ν).and (monotonic_le _)) (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
        (.const 1) .id ((PolyBounded.const 1).add (PolyBounded.id.mul (polyBounded_of_pbound ht.pbound)))
        (.of_forall fun n S ε _ h A hA => ?_))
    refine (Indist.unpredictable_spelledOut (h.1.mono (by omega) le_rfl) A hA).trans ?_
    push_cast
    linarith [h.2]

end OneWayFunctionExists
end Cryptography
