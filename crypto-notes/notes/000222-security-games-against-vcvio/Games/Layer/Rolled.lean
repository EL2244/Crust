import Games.Layer.Rolls
import Games.Layer.Within
/-! Dice can draw the law of a program with dice under oracles whose answers dice can draw. -/
open Sylvanite
namespace Games
variable {Q Q' A M PK SK S α σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem Rolls.run {c : Comp Q R α} (hc : Rolls c) {h : ∀ q, σ → PMF (R q × σ)} (hh : ∀ q s, Rolled (h q s)) (s) : Rolled (c.run h s) := by
  obtain ⟨d, hd⟩ := hc
  rw [← hd]; clear hd
  induction d generalizing s with
  | pure a => exact .pure _
  | unif n k ih => exact (Rolled.unif _).bind fun i => ih i s
  | query q k ih => exact (hh q s).bind fun o => ih _ _

/-- Under a random oracle. -/
theorem Rolls.rom [inst : DecidableEq Q] {c : Comp Q R α} (hc : Rolls c) {D : ∀ q, PMF (R q)} (hD : ∀ q, Rolled (D q)) : Rolled (rom D c) :=
  (hc.run (fun q L => by unfold ro; split; exacts [.pure _, (hD q).map _]) _).map _

theorem Rolls.subst {c : Comp Q R α} (h : Rolls c) {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, Rolls (g q)) : Rolls (c.subst g) := by
  obtain ⟨d, h⟩ := h; choose g' hg using hg
  refine ⟨Faest.Prog.lift (S' := ⟨Q', R'⟩) g' d, fun σ o s => ?_⟩
  rw [dice_lift (S' := ⟨Q', R'⟩), run_subst, run_subst, h]; congr; funext q s; exact hg q ..

theorem Rolls.dice (d : Dice Q R α) : Rolls (dice d) := ⟨d, .refl _⟩

theorem Scheme.Rolls.forge {X : Scheme Q R M PK SK S} (h : X.Rolls) (fresh) {B : Forger Q R M PK S} (hB : ∀ pk, Games.Rolls (B pk)) :
    Games.Rolls (X.forge fresh B) :=
  h.keygen.bind fun _ => ((hB _).sim (by
    rintro (q | m) l
    exacts [.query q fun _ => .pure _, (h.sign ..).bind fun _ => .pure _]) _).bind fun _ => (h.verify ..).bind fun _ => .pure _

/-- A uniform value among those that pass a test. -/
theorem Rolled.filter [Fintype α] [Nonempty α] (s : Set α) (h) : Rolled ((PMF.uniformOfFintype α).filter s h) := by
  classical
  have ⟨a, ha, _⟩ := h
  have : Nonempty s := ⟨⟨a, ha⟩⟩
  have e : (PMF.uniformOfFintype α).filter s h = (PMF.uniformOfFintype s).map Subtype.val := by
    ext x
    have n : (Fintype.card α : ENNReal) ≠ 0 := by simp
    have sum : ∑' y, s.indicator (PMF.uniformOfFintype α) y = Fintype.card s * (Fintype.card α : ENNReal)⁻¹ := by
      rw [← tsum_subtype]; simp
    rw [PMF.filter_apply, sum, PMF.map_apply]
    by_cases hx : x ∈ s
    · rw [tsum_eq_single ⟨x, hx⟩ fun y hy => if_neg fun e => hy (Subtype.ext e.symm), if_pos rfl, Set.indicator_of_mem hx, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply, ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_comm, mul_assoc, ENNReal.mul_inv_cancel n (by simp), mul_one]
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact (ENNReal.tsum_eq_zero.2 fun y : s => if_neg fun e : x = y.1 => hx (e ▸ y.2)).symm
  exact e ▸ (Rolled.unif s).map _

variable [DecidableEq Q] [Fintype A] [Nonempty A]

theorem exists_within (d : Dice Q (fun _ => A) α) : ∃ T, Within T (dice d) := by
  induction d with
  | pure a => exact ⟨∅, trivial⟩
  | unif n k ih => choose T h using ih; exact ⟨Finset.univ.biUnion T, fun j => (h j).mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ j))⟩
  | query q k ih =>
    choose T h using ih
    exact ⟨insert q (Finset.univ.biUnion T), Finset.mem_insert_self .., fun j =>
      (h j).mono ((Finset.subset_biUnion_of_mem T (Finset.mem_univ j)).trans (Finset.subset_insert ..))⟩

/-- Programs with dice that give an output with the same chance for each function do so under the random oracle. -/
theorem rom_of_eval {c c' : Comp Q (fun _ => A) α} (h : Rolls c) (h' : Rolls c') {a} (e : ∀ H, c.eval H a = c'.eval H a) :
    rom (unif _) c a = rom (unif _) c' a := by
  obtain ⟨d, h⟩ := h; obtain ⟨d', h'⟩ := h'
  obtain ⟨T, w⟩ := exists_within d; obtain ⟨T', w'⟩ := exists_within d'
  rw [← h.rom, ← h'.rom, rom_within (w.mono (Finset.subset_union_left (s₂ := T'))), rom_within (w'.mono (Finset.subset_union_right (s₁ := T)))]
  simp only [PMF.bind_apply, h.eval, h'.eval, e]

end Games
