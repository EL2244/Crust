import Vrf.Hash.OneInput.Witness.Play
/-! # An attacker with one query -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Common.Ahead Vrf.Core Vrf.View Function Matrix
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono mean_const
open scoped ENNReal
variable {Msg X α β : Type} {s : Shape Msg} (e : s.Pt ↪ X) {n : ℕ} (χ : PMF (Fin n → Half)) (b : Bool)

theorem mass_unit {S : Regs} (z : S.Basis) : Quantum.mass (unit z) = 1 := by
  rw [Quantum.mass, Finset.sum_eq_single z (fun _ _ h => by simp [unit, h]) (by simp)]; simp [unit]
theorem born_unit {S : Regs} (z : S.Basis) : born (Textbook.measure S) (unit z) = .pure (Fintype.equivFin _ z).castSucc := by
  ext o
  have : Textbook.measure S o *ᵥ unit z = if (Fintype.equivFin _ z).castSucc = o then unit z else 0 := by
    funext u
    rw [Textbook.measure, mulVec_diagonal]
    by_cases h : u = z
    · subst h; split <;> simp
    · split <;> split <;> simp [unit, h]
  rw [born_apply (by convert Textbook.measure_keeps (S := S)) (mass_pos.1 (by rw [mass_unit]; exact one_pos)), this, mass_unit]
  by_cases k : (Fintype.equivFin _ z).castSucc = o
  · simp [k, mass_unit]
  · simp [k, PMF.pure_apply, Ne.symm k]
section
variable {I Q V σ : Type} {R : Q → Type} [Fintype V] [AddCommGroup V]
theorem shadow_query (f : Prog Q R V) (k : V → α) : (query f k).shadow (unit (S := slot V) (fun _ => (), 0, ())) =
    (every (S := slot V) fun _ => f).bind fun v =>
    .draw (.pure (Fintype.equivFin (slot V).Basis (fun _ => (), fun _ => v (), ())).castSucc) fun o =>
      .ret (k (if h : ∃ z : (slot V).Basis, (Fintype.equivFin _ z).castSucc = o then h.choose.2.1 0 else 0)) := by
  refine congrArg (every (S := slot V) fun _ => f).bind (funext fun v => ?_)
  have : shift (S := slot V) .univ v (unit (fun _ => (), 0, ())) = unit (S := slot V) (fun _ => (), fun _ => v (), ()) := funext fun z => by
    simp only [shift, unit, Finset.mem_univ, if_true, Prod.ext_iff, funext_iff, sub_eq_zero, Pi.zero_apply]
  rw [this, ← born_unit]; rfl
theorem read_back (y : V) : (if h : ∃ z : (slot V).Basis, (Fintype.equivFin _ z).castSucc =
    (Fintype.equivFin (slot V).Basis (fun _ => (), fun _ => y, ())).castSucc then h.choose.2.1 0 else 0) = y := by
  have h : ∃ z : (slot V).Basis, (Fintype.equivFin _ z).castSucc =
      (Fintype.equivFin (slot V).Basis (fun _ => (), fun _ => y, ())).castSucc := ⟨_, rfl⟩
  rw [dif_pos h, (Fintype.equivFin _).injective (Fin.castSucc_injective _ h.choose_spec)]
def quiet (g : (x : Q) → σ → R x × σ) (t : σ) : Sim (Prog Q R) Id where
  rel p a := ∀ (β : Type) k (y : β → σ → ℝ≥0∞), val g y (p.bind k) t = val g y (k a) t
  pure _ _ _ _ := rfl
  bind h k _ _ _ := by rw [bind_eq, Law.bind_assoc, h, k]; rfl
variable {x : Q} {f : I → R x → Option (Prog Q R V × (V → α))} {d : α} {o : Q → Bool}
theorem caps_then (hx : o x = false) (h : ∀ i r, ∀ u ∈ f i r, Law.Plain o u.1 1) : (thenQuery x f d).Caps o 1 1 1 0 :=
  ⟨mass_unit _, fun i => ⟨by simp [hx], fun r => by
    cases k : f i r with
    | none => simp only [k]; trivial
    | some u =>
      simp only [k]
      exact ⟨fun _ => h i r u k, (Finset.card_fin 1).le, le_rfl, Textbook.measure_keeps, fun _ => trivial⟩⟩⟩
theorem needs_then {i r u k q e} (h : f i r = some u) (c : (thenQuery x f d).Caps o 1 q e k) : 0 < q ∧ 0 < e := by
  have := (c.2 i).2 r
  simp only [h] at this
  exact ⟨lt_of_lt_of_le (one_pos.trans_eq (Finset.card_fin 1).symm) this.2.1, this.2.2.1⟩
theorem sends_then (h : ∀ i r, ∀ u ∈ f i r, Law.Calls o u.1 0) (i) : Law.Calls o ((thenQuery x f d).shadow i) 1 :=
  ⟨Bool.toNat_le _, fun r => by
    cases k : f i r with
    | none => simp only [k]; trivial
    | some u =>
      simp only [k]
      refine Law.calls_mono ((congrArg (Law.Calls o · 0) (shadow_query ..)).mpr (calls_seq (a := 0) (b := 0) (Law.calls_map.2 ?_)
        fun _ _ _ => trivial)) (Nat.zero_le _)
      exact cost_each (Cost.calls R o) (a := 0) fun _ => h i r u k⟩
theorem val_then (g : (x : Q) → σ → R x × σ) (y) (i t) (h : ∀ r t, ∀ u ∈ f i r, ∃ a, (quiet g t).rel u.1 a) :
    val g y ((thenQuery x f d).shadow i) t = val g y (.ask x fun r => (f i r).elim (.ret d) fun u => u.1.bind fun v => .ret (u.2 v)) t := by
  refine (val_ask ..).trans (Eq.trans ?_ (val_ask ..).symm)
  cases k : f i (g x t).1 with
  | none => simp only [k]; rfl
  | some u =>
    obtain ⟨a, ha⟩ := h _ (g x t).2 u k
    simp only [k]
    refine (congrArg (val _ _ · _) (shadow_query ..)).trans ((((quiet g _).map _ ((quiet g _).each fun _ => ha)) _ _ _).trans ?_)
    rw [val_draw, mean_pure, read_back, each_id]
    exact (ha _ (fun v => .ret (u.2 v)) y).symm
end
theorem superposed : Superposed := fun Msg X _ s e χ c m₀ m₁ => by
  refine ⟨caps_then rfl fun _ _ u h => ?_, sends_then fun _ _ u h => ?_, fun k =>
    ⟨fun h => (needs_then (i := 0) (r := (some default, ())) rfl h).1.false,
        fun h => (needs_then (i := 0) (r := (some default, ())) rfl h).2.false⟩, ?_⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, one_pos, fun _ => trivial⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨le_rfl, fun _ => trivial⟩
  · rw [predicts_eq, predicts_eq]
    refine congrArg _ (mean_congr _ fun salt _ => mean_congr _ fun ω _ => (val_then _ _ _ _ fun _ t u h => ?_).trans ?_)
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, fun _ _ _ => val_ask ..⟩
    · refine congrArg (val _ _ · _) (congrArg _ (funext fun ⟨π, _⟩ => ?_)); cases π <;> rfl
theorem budgets : Budgets := fun Msg X s e χ c m₀ m₁ P h q d k => by
  have a : (measured s e χ c m₀ m₁).Caps Sum.isLeft 1 1 1 0 := caps_then rfl fun _ _ u h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, one_pos, fun _ => trivial⟩
  refine ⟨h.2 _ _ _ _ ⟨a.1, fun i => (a.2 i).mono (fun _ => id) (by omega) (by omega) (by omega)⟩,
      h.1 _ _ fun pk => ⟨Nat.zero_le _, fun ⟨π, _⟩ => ?_⟩⟩
  cases π
  exacts [trivial, ⟨Nat.le_add_left .., fun _ => trivial⟩]
end Vrf.Hash.OneInput.Witness
