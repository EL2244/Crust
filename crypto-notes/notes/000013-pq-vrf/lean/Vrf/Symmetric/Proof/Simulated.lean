import Vrf.Symmetric.Proof.SimIdeal
/-! # From guesses beside proofs to the listing game -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask Trier Try)
open scoped ENNReal
namespace Frame
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (good : F.Key → Prop) (once : Prop) (y₀ : F.Val)
  (B : (F.proving Γ).guessing.Player (List F.In))

theorem shown_calls (w : List F.In) (s) : Law.Calls (Sum.elim (fun _ => false) fun _ => true) (F.shown Γ w s) 0 := by
  refine Law.calls_map.2 ?_
  induction w with
  | nil => trivial
  | cons x w ih =>
    rw [List.mapM_cons]
    exact Hop.calls_add (m := 0) (n := 0) (Law.calls_map.2 (Nizk.calls_via_zero (o' := Sum.elim (fun _ => false) fun _ => true) (g := fun c => call (R := Two RG V) (.inl c))
        (fun _ => And.intro le_rfl fun _ => trivial) _))
      fun _ => Hop.calls_add (m := 0) (n := 0) ih fun _ => trivial
theorem ideal_last (pk k) (h : Fine F Γ g pk k) (hk : good k) (w s t) (j : F.Tied Γ g pk k once s t) :
    (mean (fixed g (((F.asker Γ good once).last w s.1).serve (F.sim Γ T) s.2)) fun r => ind (F.Taken Γ r)) ≤
      mean (fixed g (((F.lister Γ T once y₀).last w t.1).serve F.keyed.values.guessing.host t.2)) fun r =>
        ind (F.offset r.2.2.1 ∈ r.1 ∨ F.keyed.Early r.2.2.2) := by
  obtain ⟨l, m, u, L, c, a, a', n, rfl, rfl, i⟩ := j
  obtain ⟨s₁, s₂⟩ := F.asked_spec g pk k w n
  simp only [asker, lister, serve_map, serve_seq, fixed_map, mean_map, fixed_seq, mean_bind, serve_pure, fixed_pure, mean_pure]
  erw [ask_all, mean_pure]
  refine (F.up_sim Γ T g (F.shown_calls Γ w _) _ (fun _ h => absurd rfl h) (ψ := fun _ => _) fun e he b j => ind_mono ?_).trans (mean_const ..).le
  rw [fixed_shown] at he
  obtain rfl := (PMF.mem_support_pure_iff ..).1 he
  rintro (((⟨x, y, l', d, f, e | ⟨π, e⟩⟩ | e) | e) | ⟨x, hx, e⟩)
  · obtain ⟨x', hx, ⟨⟩⟩ := List.mem_map.1 e
    obtain ⟨l', d, f⟩ := (i.hits _ _ l' d f).mono s₁
    exact .inr ⟨_, _, l', d, f, s₂ _ hx⟩
  · obtain ⟨l', d, f⟩ := (i.hits _ _ l' d f).mono s₁
    exact .inr ⟨_, _, l', d, f, s₁.subset (i.acts x y π e)⟩
  · exact absurd hk e
  · exact .inr (F.early_mono (i.won e) s₁)
  · rw [j, i.alike, i.served x hx, (h.valid _).2] at e
    exact .inl (List.mem_map.2 ⟨_, e, rfl⟩)
theorem ideal_le (h : F.Honest Γ good) (q : F.Quiet Γ T) (h0 : ∀ z, Γ.set Γ.start z = none) (same : ∀ s s', Γ.same s s' → s.x = s'.x)
    (o : ¬ once → ∀ z, T.salted z = []) :
    fixed g (Prod.fst <$> Γ.ideal true (Γ.orGuessed (T.run ((F.asker Γ good once).run B ())))) True ≤
      fixed g ((F.keyed.values.guessing.game F.keyed.lists).run ((F.lister Γ T once y₀).run B) ()) True +
        fixed g ((¬ good ·.2) <$> F.keygen) True := by
  obtain ⟨loud, q, q₁, q₂⟩ := q
  rw [ideal_eq, run_nest, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map]
  rw [← mean_add]
  simp only [← Quantum.Code.run.eq_def]
  refine le_of_eq_of_le (by simp only [asker, serve_seq, fixed_seq, mean_bind]; rfl) (F.up_sim Γ T g q₁ _ (fun z h => ⟨h0 z, q z h⟩) fun y hy a j => ?_)
  by_cases hk : good y.2
  swap
  · exact (mean_le_one fun _ => mean_le_one fun _ => mean_le_one fun _ => mean_le_one fun _ => ind_le_one _).trans (le_add_left (ind_pos hk).ge)
  have f := Fine.of h same hy hk
  refine le_add_right ((F.up_sim Γ T g (q₂ y.1) _ (fun z h => ⟨h0 z, q z h⟩) (ψ := fun _ => _) fun d hd b j' => ?_).trans (mean_const ..).le)
  rw [fixed_read] at hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  have e : fixed g (((F.lister Γ T once y₀).first y.1).serve F.keyed.values.guessing.host (y.1, y.2, [])) =
      .pure ((y.1, y.1, F.data g y.1, fun _ => none, Γ.start, []), y.1, y.2, []) := by
    simp only [lister, serve_seq, left_values, bind_map_left, fixed_seq, fixed_read, PMF.pure_bind]; rfl
  refine (mean_pure ..).trans_le (.trans ?_ (congrArg (fun p => mean (fixed g p) _) (run_nest ..)).ge)
  rw [fixed_seq, e, PMF.pure_bind, fixed_seq, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (h := F.asking Γ T g once good) (h' := F.listing Γ T g once y₀) (F.Tied Γ g y.1 y.2 once) (fun _ => False)
    (fun _ _ h => h.elim) (fun c s t j φ φ' H _ => F.ideal_step Γ T g _ _ once good y₀ f o c s t j φ φ' H) (fun _ _ h => h.elim)
    (fun w s t j => (F.ideal_last Γ T g good once y₀ _ _ f hk w s t j).trans (mean_mono _ fun _ _ => (mean_pure ..).ge)) _
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun u => (j' u).trans (j u), by simp [Served], by simp, by simp, by simp, by simp, by simp, False.elim⟩
end Frame
theorem simulated : Simulated := fun G Z W P K RG V F rel Γ E hE T good once y₀ B h q h0 same o o' => by
  have a := hE.pr_le fun g => (F.early_le Γ g good once B h same o).trans (F.real_le Γ T g _)
  have b := hE.pr_le_add le_rfl fun g => (F.ideal_le Γ T g good once y₀ B h q h0 same o').trans (by rw [ENNReal.ofReal_zero, add_zero])
  unfold Frame.early Keyed.listing System.chance Nizk.System.slack
  linarith
end Vrf.Symmetric
