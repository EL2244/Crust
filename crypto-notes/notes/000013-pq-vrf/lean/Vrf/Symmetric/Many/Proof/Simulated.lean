import Vrf.Symmetric.Many.Proof.SimIdeal
/-! # From guesses beside proofs to the listing game -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (good : F.Key → Prop) (once : Prop) (y₀ : F.Val)
  (B : (proving F N Γ).guessing.Player (List (Seat F N)))

theorem shown_calls (w : List (Seat F N)) (s) : Law.Calls (Sum.elim (fun _ => false) fun _ => true) (shown F N Γ w s) 0 := by
  refine Law.calls_map.2 ?_
  induction w with
  | nil => trivial
  | cons x w ih =>
    rw [List.mapM_cons]
    exact Hop.calls_add (m := 0) (n := 0) (Law.calls_map.2 (Nizk.calls_via_zero (o' := Sum.elim (fun _ => false) fun _ => true) (g := fun c => call (R := Two RG V) (.inl c))
        (fun _ => And.intro le_rfl fun _ => trivial) _))
      fun _ => Hop.calls_add (m := 0) (n := 0) ih fun _ => trivial
theorem ideal_last (pk k) (h : Fine F Γ g pk k) (hk : ∀ i, good (k i)) (w s t) (j : Tied F Γ g pk k once s t) :
    (mean (fixed g (((asker F N Γ good once).last w s.1).serve (F.sim Γ T) s.2)) fun r => ind (F.Taken Γ r)) ≤
      mean (fixed g (((lister F N Γ T once y₀).last w t.1).serve (keys F N).values.guessing.host t.2)) fun r =>
        ind ((∃ i, (i, F.offset (r.2.2.1 i)) ∈ r.1) ∨ (keys F N).Early r.2.2.2) := by
  obtain ⟨l, m, u, L, c, a, a', n, rfl, rfl, i⟩ := j
  obtain ⟨s₁, s₂⟩ := asked_spec F g pk k w n
  simp only [asker, lister, serve_map, serve_seq, fixed_map, mean_map, fixed_seq, mean_bind, serve_pure, fixed_pure, mean_pure]
  erw [ask_all, mean_pure]
  refine (F.up_sim Γ T g (shown_calls F Γ w _) _ (fun _ h => absurd rfl h) (ψ := fun _ => _) fun e he b j => ind_mono ?_).trans (mean_const ..).le
  rw [fixed_shown] at he
  obtain rfl := (PMF.mem_support_pure_iff ..).1 he
  rintro ((((⟨x, y, l', d, f, e | ⟨π, e⟩⟩ | e) | ⟨j, e⟩) | e) | ⟨x, hx, e⟩)
  · obtain ⟨x', hx, ⟨⟩⟩ := List.mem_map.1 e
    obtain ⟨l', d, f⟩ := (i.hits _ _ l' d f).mono s₁
    exact .inr ⟨_, _, l', d, f, s₂ _ hx⟩
  · obtain ⟨l', d, f⟩ := (i.hits _ _ l' d f).mono s₁
    exact .inr ⟨_, _, l', d, f, s₁.subset (i.acts x y π e)⟩
  · exact absurd h.inj e
  · exact absurd (hk j) e
  · exact .inr (early_mono F (i.won e) s₁)
  · obtain ⟨x, rfl⟩ := i.served x hx
    rw [j, i.alike, (h.valid _).2] at e
    exact .inl ⟨x.1, List.mem_filterMap.2 ⟨_, e, congrArg (Option.map _) (holder_self h.inj x.1)⟩⟩
theorem ideal_le (h : F.Honest Γ good) (q : F.Quiet Γ T) (h0 : ∀ z, Γ.set Γ.start z = none)
    (same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) (o : ¬ once → ∀ z, T.salted z = []) :
    fixed g (Prod.fst <$> Γ.ideal true (Γ.orGuessed (T.run ((asker F N Γ good once).run B ())))) True ≤
      fixed g (((keys F N).values.guessing.game (F.keyed.listsAny N)).run ((lister F N Γ T once y₀).run B) ()) True +
        fixed g ((fun y => (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1) <$> (keys F N).keygen) True := by
  obtain ⟨loud, q, q₁, q₂⟩ := q
  have q₁ : Law.Calls (Sum.elim (fun _ => false) loud) (keys F N).keygen 0 := Law.calls_map.2 (Hop.calls_each (n := 0) fun _ => q₁)
  have q₂ (pk) : Law.Calls (Sum.elim (fun _ => false) loud) (reads F N pk) 0 := Hop.calls_each (n := 0) fun _ => q₂ _
  rw [Frame.ideal_eq, Frame.run_nest, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true]
  have mem (y) (hy : y ∈ (fixed g (keys F N).keygen).support) (i) : (y.1 i, y.2 i) ∈ (fixed g F.keygen).support := by
    rw [fixed_map] at hy
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact mem_all hu i
  refine .trans ?_ (add_le_add (le_of_eq ((congrArg (mean · ind) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans
    (mean_bind ..)).symm) (le_of_eq ((congrArg (mean · ind) (fixed_map ..)).trans (mean_map ..)).symm))
  rw [← mean_add]
  refine le_of_eq_of_le ((congrArg (mean · _) ((fixed_map ..).trans (congrArg _ ((congrArg (fixed g) ((congrArg (· >>= _) (serve_seq ..)).trans
    (bind_assoc ..))).trans (fixed_seq ..))))).trans ((mean_map ..).trans (mean_bind ..)))
    (F.up_sim Γ T g q₁ _ (fun z h => ⟨h0 z, q z h⟩) fun y hy a j => ?_)
  by_cases hk : (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1
  · exact (mean_le_one fun _ => ind_le_one _).trans (le_add_left (ind_pos hk).ge)
  have f := Fine.of h same (mem y hy) hk
  simp only [fixed_seq, mean_bind]
  refine le_of_eq_of_le ((congrArg (mean · _) ((congrArg (fixed g) (serve_seq ..)).trans (fixed_seq ..))).trans (mean_bind ..)) (le_add_right ?_)
  refine ((F.up_sim Γ T g (q₂ y.1) _ (fun z h => ⟨h0 z, q z h⟩) (ψ := fun _ => _) fun d hd b j' => ?_).trans (mean_const ..).le)
  rw [fixed_reads] at hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  have e : fixed g (((lister F N Γ T once y₀).first y.1).serve (keys F N).values.guessing.host (y.1, y.2, [])) =
      .pure ((y.1, y.1, datas F g y.1, fun _ => none, Γ.start, []), y.1, y.2, []) := by
    simp only [lister, serve_seq, left_values, bind_map_left, fixed_seq, fixed_reads, PMF.pure_bind]; rfl
  refine (mean_pure ..).trans_le (.trans ?_ (congrArg (fun p => mean (fixed g p) _) (Frame.run_nest ..)).ge)
  simp only [System.game]
  rw [fixed_seq, e, PMF.pure_bind, fixed_seq, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (h := asking F Γ T g once good) (h' := listing F Γ T g once y₀) (Tied F Γ g y.1 y.2 once) (fun _ => False)
    (fun _ _ h => h.elim) (fun c s t j φ φ' H _ => ideal_step F Γ T g _ _ once good y₀ f o c s t j φ φ' H) (fun _ _ h => h.elim)
    (fun w s t j => (ideal_last F Γ T g good once y₀ _ _ f (fun i => not_not.1 fun c => hk (.inl ⟨i, c⟩)) w s t j).trans
      (mean_mono _ fun _ _ => (mean_pure ..).ge)) _
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun u => (j' u).trans (j u), by simp [Served], by simp, by simp, by simp, by simp, by simp, False.elim⟩
theorem simulated : Simulated := fun G Z W P K RG V F rel Γ E hE N T good once y₀ B h q h0 same o o' => by
  have a := hE.pr_le fun g => (early_le F Γ g good once B h same o).trans (F.real_le Γ T g _)
  have b := hE.pr_le_add le_rfl fun g => (ideal_le F Γ T g good once y₀ B h q h0 same o').trans (by rw [ENNReal.ofReal_zero, add_zero])
  unfold early Keyed.listingAny Keyed.flawed System.chance Nizk.System.slack
  linarith
end Vrf.Symmetric.Many
