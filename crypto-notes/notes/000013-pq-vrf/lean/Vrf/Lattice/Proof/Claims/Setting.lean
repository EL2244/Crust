import Vrf.Lattice.Proof.Claims.Count
import Vrf.Lattice.Proof.Claims.Numbers
import Vrf.Math.Leftover.Main
import Vrf.Math.Leftover.Proof.Half
import Vrf.Lattice.Statement.Step6
/-! # Step 6 of Theorem 4 meets the premises of `Vrf.Qrom.Rerand` -/
noncomputable section
namespace Vrf.Lattice.Claims
open Classical Common Leftover Subgaussian Qrom
open scoped ENNReal

theorem valueIsDot : ValueIsDot := fun P h b k => funext fun i => by
  have : i.val < 256 := i.2.trans_le ((Nat.le_of_dvd (by norm_num) h.1).trans (by norm_num))
  have e : Step6.pos P i = ⟨i, this⟩ := Fin.ext (Nat.mod_eq_of_lt this)
  simp only [lift, scalars, ← map_mul, ← map_sum, dot, at', this, dif_pos, e, ← ZMod.val_intCast]
  rfl
theorem pi_eval {κ β : Type} [Fintype κ] (p : κ → PMF β) (j : κ) : (Subgaussian.pi p).map (· j) = p j :=
  ext_mean fun g => by simpa using mean_pi_apart p j g (fun _ => 1) fun _ _ => rfl
theorem proxy_pi {κ ι β : Type} [Fintype κ] [Fintype ι] {p : PMF β} {φ : β → ι → ℝ} {v : ℝ} (h : Proxy p φ v) :
    Proxy (Subgaussian.pi fun _ : κ => p) (fun x (i : κ × ι) => φ (x i.1) i.2) v := fun a => by
  simp only [Fintype.sum_prod_type, Finset.mul_sum (s := (Finset.univ : Finset κ)), Finset.sum_div (s := (Finset.univ : Finset κ))]
  simp only [ofReal_exp_sum (Finset.univ : Finset κ)]
  exact (mean_pi_prod (fun _ => p) fun k b => .ofReal (Real.exp (∑ i, a (k, i) * φ b i))).le.trans
    (Finset.prod_le_prod' fun k _ => h fun i => a (k, i))
theorem proxy_key (n d : ℕ) : Proxy (X := Leftover.Vec n d ℤ) (Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin d => Leftover.ternary)
    (fun k (i : Fin n × Fin d) => k i.1 i.2) (2 / 3) :=
  proxy_pi (κ := Fin n) (φ := fun (x : Fin d → ℤ) i => (x i : ℝ)) (Proxy1.pi proxies.1)
/-- `secret`, with noise of the law ψ. -/
def Step6.secretWith (S : Step6) (ψ : PMF ℤ) : PMF (Vec S.P.n6 × (Fin S.M → S.Low)) :=
  (Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin 256 => Leftover.ternary).bind fun k =>
    (Subgaussian.pi fun _ => Subgaussian.pi fun _ => ψ).map fun e => (k, fun j i => (e j i : ℤ))
/-- The numbers hold for noise of the law ψ, whose sum over a uniform subset has the proxy V as far as the tail needs it. -/
def Step6.Bears (S : Step6) (ψ : PMF ℤ) (lucky twice : ℕ) : Prop := ∃ V L : ℝ, 0 < V ∧ (S.E - 9 / 16) / V ≤ L ∧
  Proof.ThinTo (Subgaussian.pi fun _ : Fin S.M => ψ) V L ∧ S.HoldsWith V lucky twice
theorem Step6.Holds.bears {S : Step6} {lucky twice : ℕ} (h : S.Holds lucky twice) : S.Bears Leftover.ternary lucky twice :=
  ⟨S.M / 3, _, by have := h.2.2.2.1.2; positivity, le_rfl, fun l _ => (proxies.2 _).1 l, h⟩
/-- Gaussian noise of deviation 3.2 has V = 5.1216·M up to L = 1/64. -/
theorem Step6.Checks.bears {S : Step6} {lucky twice k : ℕ} (h : S.Checks 5.1216 lucky twice k) (l : 64 * S.E ≤ 5 * S.M) :
    S.Bears (gauss 3.2) lucky twice := by
  have M0 : (0 : ℝ) < S.M := Nat.cast_pos.2 h.2.2.2.1.2
  have l' : (64 * S.E : ℝ) ≤ 5 * S.M := by exact_mod_cast l
  refine ⟨_, 1 / 64, ?_, ?_, ?_, holdsWith S (by norm_num) k h⟩
  · positivity
  · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  · have := Proof.thinTo_pi (proxy_gauss (s := 3.2) (by norm_num)) S.M (1 / 64)
    rwa [show ((3.2 : ℝ) ^ 2 / 2 + (3.2 ^ 2) ^ 2 * (1 / 64) ^ 2 / 16) = (5.1216 : ℚ) by norm_num] at this
theorem meetsWith (S : Step6) [NeZero S.P.q] {ψ : PMF ℤ} {lucky twice : ℕ} (H : S.Bears ψ lucky twice)
    (K I X Z : Type) (χ : PMF (K × I × (Fin S.M → S.Low))) (μ dot) (key : K → Vec S.P.n6) (G : X → _ → _ → _ → Z)
    (law : χ.map (fun s => (key s.1, s.2.2)) = S.secretWith ψ) (hd : ∀ s ∈ χ.support, ∀ b, dot s.1 b = scalars (Step6.pos S.P) (key s.1) b) :
    let T := S.setting χ μ dot key G
    T.Sound false (1 / 2 ^ lucky) ∧ T.Rare (√(1 / 2 ^ twice)) ∧ T.leftover ≤ 1 / 2 ^ (4 * S.P.T + 1) := by
  intro T
  obtain ⟨V, L, hV, hL, thin, fits, q, ρ, ⟨hE, -⟩, len, tl, fr⟩ := H
  replace hE : (9 / 16 : ℝ) ≤ S.E := le_trans (by norm_num) (Nat.one_le_cast.2 hE)
  have B0 : 0 ≤ S.B := by unfold Step6.B; positivity
  refine ⟨⟨(exact _ _ _ _ q).2.2 _ _ _, fun x y w w' n f => ?_, ?_⟩, ⟨by positivity, fun _ _ => (rare _ fits _ B0).trans ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := steady _ fits _ w w' n f
    simp only [T, Step6.setting, a, b]
  · have N := Proof.noiseTo (n := S.P.n6) (M := S.M) (Step6.pos S.P)
      (Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin 256 => Leftover.ternary)
      (Subgaussian.pi fun _ => Subgaussian.pi fun _ => ψ) (2 / 3) V L (9 / 16) S.E q ρ hE (by norm_num) hV hL (proxy_key _ _) fun i => by
        rw [← pi_map (fun _ => _) fun _ (e : Fin S.P.m → ℤ) => e i]; simp only [pi_eval]; exact thin
    let F (k : Vec S.P.n6) (e : Fin S.M → S.Low) (b : Fin S.M → S.Wide) (c : T.C) (u : Fin S.M → Bool) :=
      let p := subsetSum (fun j => (b j, fun i => scalars (Step6.pos S.P) k (b j) i + e j i)) u
      ind (¬ Near S.B (scalars (Step6.pos S.P) k (Leftover.hash S.P.q S.P.Q c p.1)) (guess S.P.q S.P.Q c p.2))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (ENNReal.ofReal_le_ofReal tl))
    rw [← mean_ind_set]
    simp only [mean_bind', mean_pure', mean_unif_prod]
    calc _ = mean χ fun s => mean (unif _) fun b => mean (unif _) fun u => mean (unif _) fun c => F (key s.1) s.2.2 b c u :=
          mean_congr _ fun s hs => by
            simp only [F, ← funext (hd s hs)]; rfl
      _ = mean (S.secretWith ψ) fun s => mean (unif _) fun b => mean (unif _) fun c => mean (unif _) fun u => F s.1 s.2 b c u := by
          rw [← law, mean_map]; exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_comm ..
      _ ≤ _ := by
          rw [mean_comm]; refine mean_le _ fun b _ => ?_
          rw [mean_comm]; refine mean_le _ fun c _ => ?_
          have := N b c
          simp only [Step6.secretWith, mean_bind, mean_map, F, Step6.B]
          push_cast
          exact this
  · exact Real.le_sqrt_of_sq_le (by simpa using (Rat.cast_le (K := ℝ)).2 fr)
  · have c : (Fintype.card (T.B × T.V) : ℝ) = S.Q' ^ (256 * S.P.n6 + S.P.m) := by
      rw [Fintype.card_congr (α := T.B × T.V) (β := (Fin S.P.n6 → Fin 256 → ZMod S.Q') × (Fin S.P.m → ZMod S.Q')) (Equiv.refl _)]
      simp [pow_add, pow_mul]
    have l : (S.Q' : ℝ) ^ (256 * S.P.n6 + S.P.m) * 2 ^ (2 * (4 * S.P.T)) ≤ 2 ^ S.M := by exact_mod_cast len
    rw [Rerand.Setting.leftover, c, pow_succ, ← div_div]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) two_pos.le
    rw [div_pow, one_pow, ← pow_mul, mul_comm _ 2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact l
theorem meets : Meets := fun S _ _ _ H => meetsWith S H.bears
/-- Witness: the premises of `Meets` on the law and on `dot` hold together, and 0 is fragile. -/
theorem witness (S : Step6) [NeZero S.P.q] : (∃ (χ : PMF (Vec S.P.n6 × Unit × (Fin S.M → S.Low))) (dot : _ → S.Wide →+ S.Low),
    χ.map (fun s => (s.1, s.2.2)) = S.secret ∧ ∀ s ∈ χ.support, ∀ b, dot s.1 b = scalars (Step6.pos S.P) s.1 b) ∧
    (0 < S.P.m → Fragile S.P 0 0) :=
  ⟨⟨S.secret.map fun s => (s.1, (), s.2), fun k => .mk' (scalars (Step6.pos S.P) k) fun a b => by
      funext i; simp [scalars, add_mul, Finset.sum_add_distrib], by rw [PMF.map_comp]; exact PMF.map_id _, fun _ _ _ => rfl⟩,
    fun h _ _ => ⟨⟨0, h⟩, 0, by simp [lift]⟩⟩
end Vrf.Lattice.Claims
