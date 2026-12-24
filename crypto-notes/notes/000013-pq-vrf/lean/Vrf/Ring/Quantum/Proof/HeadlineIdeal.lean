import Vrf.Ring.Quantum.Proof.HeadlineParts
import Vrf.Ring.Quantum.MainIdeal
/-! # The reductions' games at Ascon's permutation, and with an ideal one in its place -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Vrf.Qrom Vrf.Ideal
variable {X G α : Type} [Fintype X] {RG : G → Type}
theorem fill_toMode (H : Option X → Block) (p : Prog _ (Two (hashed asconWorld (Option X) Block).R RG) α) :
    (p.via toMode).via (Math.fill ((atAscon X).g ((H, Ascon.P), ()))) = p.via (Math.fill ((hashed asconWorld (Option X) Block).g (H, ()))) := by
  rw [via_via]; congr 1; funext c
  rcases c with (z | z | z) | g <;> first | rfl | exact bind_ret _
theorem by_toMode (E : Env G RG) (p : (hashed asconWorld (Option X) Block).Ω → Prog _ (Two (hashed asconWorld (Option X) Block).R RG) Prop)
    (p' : (atAscon X).Ω → Prog _ (Two (atAscon X).R RG) Prop) (e : ∀ H, p' ((H, Ascon.P), ()) = (p (H, ())).via toMode) :
    chanceBy _ E p = chanceBy (atAscon X) E p' := by
  rw [chanceBy, chanceBy, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  have m (A D : Type) [Fintype A] [Fintype D] [Nonempty D] [Fintype (A → D)] : (hashed asconWorld A D).μ = (unif (A → D)).map (·, ()) :=
    congrArg₂ PMF.bind (congrArg (@unif _ · _) (Subsingleton.elim ..)) (funext fun H => PMF.pure_bind ..)
  rw [m, mean_map, mean_map]; congr 2; funext H
  rw [← Owned.law_fill, ← Owned.law_fill, e, fill_toMode]
theorem telling_toMode {U} (f t) (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block α) :
    telling (W := atAscon X) f t D.toMode = (telling f t D).via toMode := by
  simp only [telling, Teller.toMode, via_via]; congr 1; funext c
  rcases c with (z | g) | e | e <;> rfl
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (r : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α}
    (l : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true (r x)) fun y _ => ih y (l y)
theorem lands_both {E : Env G RG} {q d h n U v : ℕ} {D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block Prop}
    (tb : Quantum.Tabled E all) (hU : U ≤ 2 ^ 29) (hn : n ≤ 2 ^ 65) (fit : D.Fits all 1 q d h v) (off : Law.Calls (Tell.off none) D n) :
    tell (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ≤ √(8 * Core.work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 60 ∧
    tell (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ≤ splitCost q d h n (1 / 2 ^ 128) + 1 / 2 ^ 60 := by
  refine idealTellPage _ _ _ _ _ _ _ _ E mapsSized.1 tb mapsSized.2 U none _ q d h v n hU hn ⟨?_, ?_⟩ ?_
  · refine (Owned.counted_draw (.pure ()) fit.1 (f := fun _ => _) (fun _ => ?_) fun _ => ?_).same (Prog.Same.sample_pure () fun _ => D.toMode).symm
    · rintro ((z | g) | e | e) <;> exact Hop.calls_call _ le_rfl
    · rintro ((z | g) | e | e) hx
      exacts [reads_call rfl le_rfl, reads_call rfl le_rfl, (nomatch hx), reads_call rfl le_rfl]
  · exact calls_via_one fit.2 (by rintro ((z | g) | e | e) <;> exact Hop.calls_call _ le_rfl)
  · exact calls_via_one off (by rintro ((z | g) | e | e) <;> exact Hop.calls_call _ le_rfl)
theorem landsSplit : LandsSplit := fun _ _ _ _ _ _ _ _ _ _ _ _ tb hU hn fit off => (lands_both tb hU hn fit off).2
theorem landsIdeal : LandsIdeal := fun X G _ RG E q d h n tb => by
  have val (H : Option X → Block) (k a) : (modeAt k a).val ((H, Ascon.P), ()) = (Setup.F X asconWorld k a).val (H, ()) :=
    (mapsFit.2.2.2.2 k (H a)).symm
  refine ⟨fun U v D => ⟨?_, fun hU hn fit off => ?_⟩, fun B => ⟨?_, fun l => ?_⟩⟩
  · unfold tell tellReal tellIdeal
    rw [by_toMode E, by_toMode E (fun _ => _)] <;> intro H <;> simp only [via_bind, via_sample, telling_toMode, val]
  · exact (lands_both tb hU hn fit off).1
  · unfold twin
    exact by_toMode E _ _ fun H => by simp only [via_map, val]
  · have := idealTwinPage _ _ _ _ _ _ _ _ E mapsSized.1 tb mapsSized.2 (B.via toMode) 1 q d h n ⟨?_, leaves_via _ l.2⟩
    · simpa using this
    refine Counted.mono (j := 1 * 1) (h := 1 * h) (l.1.via ?_) (by simp) le_rfl le_rfl (by simp)
    rintro (z | g)
    exacts [reads_call rfl (Bool.toNat_le _), reads_call rfl le_rfl]
theorem joined_of {M : Type} {C : Scheme (hashed asconWorld (Option X) Block) KeyBits X M Block} (L : C.Listed) {T E₀}
    (e : C.F = Setup.F X asconWorld) (tb : Quantum.Tabled E₀ all) : L.Joined T E₀ := fun Y _ _ U q d h n => by
  have tb' := honestMarks.2 _ X Block Y _ E₀ tb
  refine ⟨fun A hU hn l => ?_, fun B l => ?_⟩
  · have := (landsIdeal X _ _ _ q d (h + 2 * n) n tb').1 U (U + n) (L.teller T A)
    exact ⟨e ▸ this.1, by exact_mod_cast this.2 hU hn l.1 l.2, landsSplit X _ _ _ q d _ n U _ _ tb' hU hn l.1 l.2⟩
  · have := (landsIdeal X _ _ _ q d h n tb').2 B
    exact ⟨e ▸ this.1, this.2 l⟩
end Vrf.Ring.QHonest
