import Vrf.Nizk.Witness.Linear
/-! # Broken systems lose -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common Function Vrf.Nizk.System
variable {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (ν : (z : Z) → PMF (V z))
theorem deciding_sound (o : Option W) : (deciding Γ o).SimSound ν fun _ _ _ => 0 := fun G α RG E X q n m _ =>
  (pr_zero _ (leaves_map_iff.2 (leaves_serve (Inv := fun t : (deciding Γ o).State => ¬ t.lied) (fun c t h => by
    have k := (deciding Γ o).step (RG := RG) false c t
    cases c with
    | other g => exact leaves_mono k fun _ k => k ▸ h
    | hash z => exact leaves_mono k fun _ k => k.2.2.1 ▸ h
    | simulate s => exact leaves_mono k fun _ k => k.2.2.1 ▸ h
    | check s π => exact fun l => l.elim h fun l => l.2 (of_decide_eq_true l.1.1)
    | guesses => exact h) X id))).le
theorem sending_loses (code : W → P) {s w w'} (h : rel s w) (h' : rel s w') (ne : code w ≠ code w') (ε : ℕ → ℕ → ℝ)
    (l : ε 0 1 < 1 / 2) : ¬ (sending Γ code).Hides ν ε := fun H => by
  let B (w : W) : Asker (fun _ : Empty => Unit) V S W P Prop := (· = some (code w)) <$> call (Ask.prove s w)
  let I : World (fun _ : Empty => Unit) V (Option P) := Prod.fst <$> own (Γ.simulate s Γ.start)
  have e (w) (h : rel s w) : (sending Γ code).slack (rom .closed ν) (B w) = 1 - (rom .closed ν).Pr ((· = some (code w)) <$> I) := by
    have a : (sending Γ code).Admits [] s w := ⟨h, by simp⟩
    rw [slack_eq, pr_one _ (p := (sending Γ code).real (B w)) (by simp only [B, real, serve_map, serve_call, realHost, if_pos a]; exact rfl)]
    simp only [B, I, serve_map, serve_call, simHost, if_pos a, Functor.map_map]
    simp [Hit, sending]
  have a := H _ _ .closed (B w) 0 1 ((Asker.Fits.prove _ _).map _)
  have b := H _ _ .closed (B w') 0 1 ((Asker.Fits.prove _ _).map _)
  have c := (rom .closed ν).pr_mono_map I (A := (· = some (code w))) (B := fun r => ¬ r = some (code w'))
    fun r _ x y => ne (Option.some.inj (x.symm.trans y))
  have d := (rom .closed ν).pr_not ((· = some (code w')) <$> I)
  rw [Functor.map_map] at d
  rw [e w h] at a; rw [e w' h'] at b; linarith
theorem broken : Broken := fun S W Z P K V rel Γ ν => by
  refine ⟨fun s π h => ⟨fun ε l H => ?_, fun ε l => ?_⟩, fun s w h ε l => ⟨fun H => ?_, fun H => ?_⟩,
    fun s w w' π h h' o ho => ⟨deciding_sound Γ ν o, fun ε l H => ?_⟩, fun code s w w' h h' ne => sending_loses Γ ν code h h' ne⟩
  · exact l.not_ge ((pr_one _ (by exact ⟨rfl, h⟩)).ge.trans (H _ _ .closed (pure (s, π)) 0 trivial))
  · have : ¬ (accepting Γ).SimSound ν ε := fun H => l.not_ge ((pr_one _ (by exact .inr ⟨⟨rfl, by simp⟩, h⟩)).ge.trans
      (H _ _ _ .closed (call (Try.check s π)) 0 0 1 (.check s π)))
    exact ⟨this, fun H => this H.simSound⟩
  · refine l.not_ge ((pr_one _ ?_).ge.trans (H _ _ .closed (pure (s, w)) 0 trivial))
    refine Hop.leaves_bind (P := (· = false)) (leaves_own (Hop.leaves_bind (Hop.leaves_true _) fun π _ => ?_)) fun _ e => ⟨h, e⟩
    cases π <;> exact rfl
  · exact l.not_ge ((pr_one _ (by exact ⟨h, rfl⟩)).ge.trans (H _ _ .closed (pure (s, w)) 0 trivial))
  · refine l.not_ge ((pr_one _ ?_).ge.trans (H _ _ _ .closed (call (Try.check s π)) 0 0 1 (.check s π)))
    refine .inr ⟨⟨decide_eq_true ⟨w, h⟩, by simp⟩, fun ⟨y, a, b⟩ => ?_⟩
    have a : o = some y := a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · cases a
    · cases a; exact h' b

/-! ## The instance on a field of `2¹²⁸` elements -/
theorem card_big : (Fintype.card Big : ℝ) = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]; norm_num
theorem flat_apply (w : Big × Big) : flat w = (w.1, 0) := rfl
theorem flat_mass (a : Big × Big) : ((unif (Big × Big)).map flat a).toReal ≤ 1 / 2 ^ 128 := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← mean_ind_eq, mean_map, mean_unif_prod, mean_comm, ← card_big]
  refine mean_le _ fun y _ => (mean_ind_mono _ (E' := (· ∈ ({a.1} : Set Big))) fun x _ e => show x = a.1 from congrArg Prod.fst e).trans
    ((mean_unif_set _ 1 (by simp)).trans (by simp [ENNReal.ofReal_inv_of_pos, Fintype.card_pos]))
theorem false_big {x y : Big} (h : y ≠ 0) : ¬ ∃ w, flat w = (x, y) := fun ⟨_, e⟩ => h (congrArg Prod.snd e).symm
theorem figures : Figures := by
  obtain ⟨a, b, c, d⟩ := linear_holds Big _ _ flat id _ flat_mass fun s s' e => ⟨0, by simp [show s = s' from e]⟩
  rw [card_big] at d
  refine ⟨⟨_, false_big (x := 0) one_ne_zero⟩, ⟨(0, 0), (0, 1), by simp, rfl⟩, rfl, a, b, ?_, ?_, d.simSound, d, by norm_num⟩
  · simpa [div_eq_mul_inv, mul_assoc] using c
  · simpa using d.simSound.sound a.start
theorem malleable : Malleable := by
  obtain ⟨a, -, -, d⟩ := linear_holds Big _ _ flat (fun s => (0, s.2)) _ flat_mass fun s s' e =>
    ⟨(s.1 - s'.1, 0), Prod.ext rfl (by simp [flat_apply, show s.2 = s'.2 from (Prod.mk.inj e).2])⟩
  rw [card_big] at d
  refine ⟨d, ⟨fun _ => rfl, a.start, a.plain, a.guesses, a.prove, a.verify, a.simulate⟩, ?_, fun ε l => ?_⟩
  · have := d.simSound.sound a.start
    simp only [Nat.cast_one] at this
    exact this
  let X : Trier (fun _ : Empty => Unit) (fun _ : (Big × Big) × Big × Big => Big) (Big × Big) (Big × Big) ((Big × Big) × Big × Big) Unit _ :=
    call (Try.simulate (0, 1)) >>= fun o => call (Try.hash ((0, 1), (o.getD 0).1)) >>= fun c =>
      call (Try.check (1, 1) ((o.getD 0).1, (o.getD 0).2 + c • (1, 0)))
  have : ¬ (apart (linear flat fun s => (0, s.2))).SimSound (fun _ => unif Big) ε := fun H => by
    refine l.not_ge ((pr_one _ ?_).ge.trans (H _ _ _ .closed X 1 1 1 (by
      refine ⟨?_, ?_, ?_⟩ <;> exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩)))
    intro z c
    simp only [Prog.serve, Prog.bind, Prog.via, call, sample, idealHost, query, apart, linear, own, Option.getD_some, if_true, Bool.false_eq_true, if_false,
      Functor.map, bind, pure, Function.comp, Leaves, id]
    refine .inr ⟨⟨@decide_eq_true _ (_) ?_, by simp⟩, false_big one_ne_zero⟩
    ext <;> simp [flat_apply]
  exact ⟨this, fun H => this H.simSound⟩
end Vrf.Nizk.Witness
