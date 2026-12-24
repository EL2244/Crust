import NodeHiding.ViewAndSampler
import NodeHiding.ToyCircuits
import NodeHiding.FieldTestsSampler
/-! The view: an instance, and tests that the premises are needed. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] (S : Setup K F)
  {P : Circ F} {x : Fin 8 → K} {W : ℕ → ℕ → K} {c : ℕ → Coin F} {a a' b b' : K}
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc

omit [CharP F 2] [Finite K] [Finite F] in
/-- a circuit with rows in all lanes: it meets Circ.Z, and tb x a b satisfies it iff a b = x₀ -/
theorem view_toy : (toy : Circ F).Z ∧ (Sat S toy x (tb x a b) ↔ a * b = x 0) := ⟨toy_Z, toy_sat S a b⟩

/-- at the main sizes all premises of view_uniform and sampler_law hold together, for two tables that differ off the zone -/
theorem view_instance : ∃ (S : Setup K64 F192) (c : ℕ → Coin F192) (t : _) (x : _) (W W₂ : ℕ → ℕ → K64),
    (toy : Circ F192).Z ∧ Sat S toy x W ∧ Sat S toy x W₂ ∧ W 65 0 ≠ W₂ 65 0 ∧ SpanTest c ∧ FoldTest K64 c ∧
      (c 41).t = some t ∧ ∀ i, Cut S c i := by
  obtain ⟨a, b, -, -, ⟨S⟩⟩ := setup_instance
  obtain ⟨c, h⟩ := passing_coins S a b
  obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.mp ((h 42).1.2.2.2.2 le_rfl)
  exact ⟨S, c, t, 0, tb 0 0 0, tb 0 1 0, toy_Z, (toy_sat S _ _).mpr (by simp), (toy_sat S _ _).mpr (by simp),
    by simp [tb], (h 42).1.2.2.1 (by norm_num), (h 42).1.2.2.2.1 (by norm_num), e, h⟩

/-- λ₁ = 0: message 23 shows a word, so the trace must end there -/
theorem leak_lam1 (h : lam1 c = 0) (n : a ≠ a') :
    (unif (Mask K F)).map (fun μ => part 23 (view S toy (tb x a b) c μ))
      ≠ (unif (Mask K F)).map fun μ => part 23 (view S toy (tb x a' b') c μ) := by
  refine law_ne (fun v => v.m (n4 1 false)) (fun μ => ?_) (fun μ => ?_) ((algebraMap K F).injective.ne n) <;>
    simp only [part, rnd, if_true, view, sent, tv, scl, h, zero_mul, add_zero] <;> exact va_tb ..

omit [Finite K] [Finite F] in
/-- λ₂ = 0: s' reads no mask -/
theorem leak_lam2 (h : lam2 c = 0) (μ : Mask K F) : (view S P W c μ).s = (view S P W c 0).s :=
  funext fun i => by simpa only [zero_add, h, zero_mul, add_zero] using add_s S (P := P) W c 0 μ i

omit [CharP F 2] in
/-- λ₃ = 0: f₁ shows a word -/
theorem leak_lam3 (h : lam3 c = 0) (e : eqn 6 (ϑ c) 0 ≠ 0) (n : a ≠ a') :
    (unif (Mask K F)).map (view S toy (tb x a b) c) ≠ (unif (Mask K F)).map (view S toy (tb x a' b') c) := by
  refine law_ne (fun v => v.f1 ⟨260, by norm_num [k0]⟩) (fun μ => ?_) (fun μ => ?_)
    fun q => (algebraMap K F).injective.ne n (mul_left_cancel₀ e q) <;>
    simp only [view, h, zero_mul, add_zero, ff_tb]

omit [Finite K] [Finite F] in
/-- without P.Z: the table satisfies toyZ, and the first equation fails as soon as the mask W[0, 0] is not zero -/
theorem needs_Z (h : lam3 c * α c * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e ≠ 0) (μ : Mask K F) :
    Sat S toyZ x (tb x a b) ∧ (Eq1 S toyZ x c (view S toyZ (tb x a b) c μ) ↔ μ.1 0 0 = 0) := by
  have w : ∀ W s r, ww (toyZ : Circ F) W s r = if s = 3 then algebraMap K F (W 0 0) else 0 := fun W s r => by
    simp only [ww, toyZ]; split_ifs
    exacts [ip_unit (by norm_num) (by norm_num) W, ip_zero W]
  have z : (toyZ : Circ F).cut.M = fun _ _ => 0 := by
    funext s r; simp only [Circ.cut, toyZ]; split_ifs with q <;> simp [q]
  have s0 : Sat S toyZ.cut x (put μ.1 (tb x a b)) := sat_put S (fun _ _ _ _ _ => by rw [z]; rfl)
    ⟨tb_shape a b, by simp [Circ.cut, toyZ, app], by simp [ww, z, ip_zero], by simp [ww, z, ip_zero],
      by simp [ww, z, ip_zero], tb_pub a b⟩ _
  refine ⟨⟨tb_shape a b, by simp [toyZ, app], by simp [w], by simp [w, tb], fun r _ => ?_, tb_pub a b⟩, ?_⟩
  · simp only [w, if_neg (show 8 ≠ 3 by norm_num)]
    exact sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul]
  have i := ident_lin S s0 (nat μ.2) c
  have f := nat_f1 S c μ s0
  rw [show ww toyZ (put μ.1 (tb x a b)) 3 = fun _ => algebraMap K F (μ.1 0 0) from funext fun r => by
    simp [w, put, nat], ext_const] at i
  simp only [view] at f
  simp only [Eq1, view]
  rw [runc_nat, i, f, show W1 S toyZ c = fun p => GG S c p + lam3 c * W' S toyZ c p from funext fun p => add_comm _ _,
    dot_lin, dot_comm, dot_lin, dot_comm _ (nat μ.2), dot_lin, dot_comm _ (GG S c), dot_comm _ (GG S c),
    dot_comm _ (W' S toyZ c), dot_comm _ (W' S toyZ c)]
  refine ⟨fun q => ?_, fun q => by rw [q, map_zero]; ring⟩
  have : α c ^ 4 * (lam3 c * α c * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e) * algebraMap K F (μ.1 0 0) = 0 := by
    linear_combination - q
  have α0 : α c ≠ 0 := fun e => h (by rw [e]; ring)
  exact (map_eq_zero _).mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero _ α0) h))
end NodeHiding.HidingResults
