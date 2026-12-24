import Vrf.Core.Proof.Tables
/-! # A count that each message raises by little in the mean, unless it leaves a mark -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Count
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q Z α β γ σ : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_fmap (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
section
variable {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {m : Q → Bool} {bad : ℕ → σ → Prop}
theorem stays (mono : ∀ j j' s, j ≤ j' → bad j s → bad j' s)
    (keep : ∀ x s j, bad j s → ∀ r ∈ (fixed g (h x s)).support, bad (j + (m x).toNat) r.2) (p : Prog Q R α) :
    ∀ n s j, Law.Calls m p n → bad j s → ∀ r ∈ (fixed g (p.serve h s)).support, bad (j + n) r.2 := by
  induction p with
  | ret a => intro n s j _ b r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact mono _ _ _ (by omega) b
  | draw q k ih => intro n s j c b r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y n s j (c y hy) b r hr
  | ask x k ih =>
    intro n s j c b r hr
    rw [Prog.serve, ← Prog.bind_eq, fixed_seq] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := c.1
    exact mono _ _ _ (by omega) (ih y.1 _ y.2 _ (c.2 _) (keep x s j b y hy) r hr)
theorem potential {cnt : σ → ℝ≥0∞} {a C : ℝ≥0∞} (mono : ∀ j j' s, j ≤ j' → bad j s → bad j' s)
    (keep : ∀ x s j, bad j s → ∀ r ∈ (fixed g (h x s)).support, bad (j + (m x).toNat) r.2)
    (step : ∀ x s, mean (fixed g (h x s)) (cnt ·.2) ≤ cnt s + (m x).toNat * a ∨
      (m x ∧ mean (fixed g (h x s)) (cnt ·.2) ≤ cnt s + C ∧ ∀ r ∈ (fixed g (h x s)).support, bad 1 r.2)) (p : Prog Q R α) :
    ∀ n s, Law.Calls m p n → mean (fixed g (p.serve h s)) (cnt ·.2) ≤
      cnt s + n * a + n * C * mean (fixed g (p.serve h s)) fun r => ind (bad n r.2) := by
  induction p with
  | ret a => intro n s _; exact (mean_pure _ _).le.trans (le_self_add.trans le_self_add)
  | draw q k ih =>
    intro n s c
    simp only [Prog.serve, fixed, mean_bind]
    rw [← mean_mul, ← mean_const q (cnt s + n * a), ← mean_add]
    exact mean_mono _ fun y hy => ih y n s (c y hy)
  | ask x k ih =>
    intro n s c
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le c.1
    have c2 := c.2; simp only [Nat.add_sub_cancel_left] at c2
    rw [Prog.serve, ← Prog.bind_eq, fixed_seq, mean_bind, mean_bind]
    set B := mean (fixed g (h x s)) fun y => mean (fixed g ((k y.1).serve h y.2)) fun r => ind (bad ((m x).toNat + n) r.2)
    have e : mean (fixed g (h x s)) (fun y => mean (fixed g ((k y.1).serve h y.2)) (cnt ·.2)) ≤
        mean (fixed g (h x s)) (cnt ·.2) + n * a + n * C * B := by
      rw [← mean_mul, ← mean_add_const, ← mean_add]
      refine mean_mono _ fun y _ => (ih y.1 n y.2 (c2 _)).trans ?_
      gcongr
      exact mean_ind_mono _ fun r _ => mono _ _ _ (by omega)
    refine e.trans ?_
    rcases step x s with t | ⟨hm, t, b⟩
    · push_cast
      calc _ ≤ cnt s + (m x).toNat * a + n * a + n * C * B := by gcongr
        _ ≤ _ := by rw [add_mul, ← add_assoc]; gcongr; exact le_add_self
    · have one : 1 ≤ B := le_mean _ fun y hy => le_mean _ fun r hr =>
        (ind_pos (by simpa [hm] using stays mono keep (k y.1) n y.2 1 (c2 _) (b y hy) r hr)).ge
      simp only [hm, Bool.toNat_true]; push_cast
      calc _ ≤ cnt s + C * B + n * a + n * C * B := by gcongr; exact t.trans (by gcongr; exact le_mul_of_one_le_right' one)
        _ = cnt s + n * a + (1 + n) * C * B := by ring
        _ ≤ _ := by gcongr; exact le_add_self
end
/-- A bound on means at each table holds on random oracles with countably many answers. -/
theorem mean_tables [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (p'' : Prog Z V γ) (φ ψ χ) {a C : ℝ≥0∞}
    (hC : C ≠ ⊤) (e : ∀ g, mean (fixed g p) φ ≤ a + C * (mean (fixed g p') ψ + mean (fixed g p'') χ)) :
    mean ((Env.random ν).law p) φ ≤ a + C * (mean ((Env.random ν).law p') ψ + mean ((Env.random ν).law p'') χ) := by
  let (z : Z) : MeasurableSpace (V z) := ⊤
  have (z : Z) : DiscreteMeasurableSpace (V z) := ⟨fun _ => trivial⟩
  have M := Quantum.Lifting.mixtures.2.1
  unfold mean at e ⊢
  rw [M _ _ _ ν p φ, M _ _ _ ν p' ψ, M _ _ _ ν p'' χ]
  simp only [Env.law_fixed]
  rw [← lintegral_add_left (by exact measurable_fixed p' ψ), ← lintegral_const_mul' _ _ hC]
  refine (lintegral_mono e).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
end Vrf.Lattice.Secrecy.Count
