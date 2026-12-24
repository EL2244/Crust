import Vrf.Vole.AesHide.Proof.Quantum.UnveilTables
import Quantum.Puncture.Main
import Quantum.Proof.UnrollLift
import Quantum.Proof.IndependentTop
/-! # The spy and the seeker under the veil are the reporter and the extractor of Quantum.Puncture -/
noncomputable section
namespace Vrf.Vole.Cipher
open Quantum hiding mean mean_bind
open Classical Common Nizk Function Quantum.Puncture Quantum.Textbook Matrix
open scoped ENNReal
variable {P : Params} {G α : Type} {RG : G → Type} {S : Regs}

section Bits
variable (l : Finset (Fin S.K)) (b : S.X → ZMod 2) (ψ : S.Basis → ℂ)
def bits (y : S.Basis) : Fin S.K → ZMod 2 := fun u => if u ∈ l then b (y.1 u) else 0
/-- The state with the bits set. -/
def marked : (flagged S).Basis → ℂ := fun z => if (unflag z).2 = bits l b (unflag z).1 then ψ (unflag z).1 else 0
theorem two_sub (a c : ZMod 2) : a - c = 0 ↔ a = c := sub_eq_zero
theorem two_back (a c : ZMod 2) : a - c = c ↔ a = 0 := by revert a c; decide
theorem shift_mark : shift (S := flagged S) l (fun x => (0, b x)) (Unrolled.beside unflag 0 ψ) = marked l b ψ := by
  funext z
  simp only [shift, Unrolled.beside, marked, unflag, Equiv.coe_fn_mk, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_sub, Prod.snd_sub,
    sub_zero, ite_self]
  refine @ite_congr _ _ _ _ _ _ _ (_) (_) (propext ?_) (fun _ => rfl) fun _ => rfl
  simp only [funext_iff, bits, Pi.zero_apply]
  exact forall_congr' fun u => by split; exacts [two_sub .., Iff.rfl]
theorem shift_clear : shift (S := flagged S) l (fun x => (0, b x)) (marked l b ψ) = Unrolled.beside unflag 0 ψ := by
  funext z
  simp only [shift, Unrolled.beside, marked, unflag, Equiv.coe_fn_mk, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_sub, Prod.snd_sub,
    sub_zero, ite_self]
  refine @ite_congr _ _ _ _ _ _ _ (_) (_) (propext ?_) (fun _ => rfl) fun _ => rfl
  simp only [funext_iff, bits, Pi.zero_apply]
  exact forall_congr' fun u => by split; exacts [two_back .., Iff.rfl]
theorem shift_plain (v : S.X → S.V) :
    shift (S := flagged S) l (fun x => (v x, 0)) (Unrolled.beside unflag 0 ψ) = Unrolled.beside unflag 0 (shift l v ψ) := by
  funext z
  simp only [shift, Unrolled.beside, unflag, Equiv.coe_fn_mk, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_sub, Prod.snd_sub,
    sub_zero, ite_self]
  exact @ite_congr _ _ _ _ _ _ _ (_) (_) rfl (fun _ => rfl) fun _ => rfl
theorem mass_marked : mass (marked l b ψ) = mass ψ := by rw [← shift_mark, mass_shift, Unrolled.mass_beside]
theorem test_marked {M : S.Basis → Prop} (h : ∀ y, M y ↔ bits l b y ≠ 0) (o) :
    test (fun z => (unflag z).2 ≠ 0) (fun _ => False) o *ᵥ marked l b ψ = marked l b (test M (fun _ => False) o *ᵥ ψ) := by
  funext z
  simp only [test, mulVec_diagonal, marked, h]
  by_cases e : (unflag z).2 = bits l b (unflag z).1
  · rw [if_pos e, if_pos e, e]
  · rw [if_neg e, if_neg e, mul_zero]
end Bits

variable (g : Qrom.Table (Checked P RG)) (T : P.St → Dg)
abbrev oracle : Asked P G → Bool := fun c => !(c matches .prove ..)
abbrev Nil : Empty ⊕ Empty → Type := Two (fun _ => Unit) fun _ => Unit
def stillHost (b : Bool) (c : Asked P G) (L : List P.St) : Prog (Empty ⊕ Empty) Nil (Told P RG c × List P.St) :=
  pure (ansAt g T b L c, nextL g L c)
/-- The game on tables as a layer that calls nothing. -/
@[reducible] def still (b : Bool) : Layer Unit (Told P RG) Prop Unit (fun _ : Empty => Unit) Prop :=
  ⟨List P.St, Empty, fun _ => Unit, fun _ => .pure (), fun _ => pure ((), []), stillHost g T b, fun a _ => pure a⟩
abbrev nil : Qrom.Table Nil := Math.join (fun _ => ()) fun _ => ()
theorem next_oracle {c : Asked P G} (h : oracle c) (L) : nextL g L c = L := by cases c <;> first | rfl | cases h
theorem routine {β : Type} {f : Prog (Asked P G) (Told P RG) β} {j} (hf : Law.Plain oracle f j) (L) :
    lawWith (shade g T) (f.serve guard L) L = .pure ((val (ansAt g T false L) f, L), L) ∧
      Prod.fst <$> f.serve (stillHost g T false) L = .ret (val (ansAt g T false L) f) := by
  induction f generalizing j with
  | ret => exact ⟨rfl, rfl⟩
  | draw => exact hf.elim
  | ask c k ih =>
    refine ⟨?_, ?_⟩
    · rw [Prog.serve, lawWith_bind, shade_guard, PMF.pure_bind, next_oracle g hf.1]; exact (ih _ (hf.2.2 _)).1
    · show Prod.fst <$> (k (ansAt g T false L c)).serve (stillHost g T false) (nextL g L c) = _
      rw [next_oracle g hf.1]; exact (ih (ansAt g T false L c) (hf.2.2 _)).2
def flagOf (L : List P.St) (f : Prog (Asked P G) (Told P RG) S.V) : ZMod 2 := if Asks (Hits g L) f then 1 else 0
theorem law_flag (L) (f : Prog (Asked P G) (Told P RG) S.V) : lawWith (shade g T) (flag L f) L = .pure ((0, flagOf g L f), L) := by
  cases f with
  | ask c k =>
    have : Asks (Hits g L) (.ask c k) ↔ Hits g L c := ⟨fun ⟨_, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, rfl, h⟩⟩
    rw [flag, lawWith_map, shade_probe, PMF.pure_map, flagOf]; simp [this]
  | _ => rw [flagOf, if_neg (by rintro ⟨_, _, e, _⟩; cases e)]; rfl
theorem fixed_layer {β : Type} (l) {v : S.X → S.V} (k : Tree S (Empty ⊕ Empty) Nil β) (ψ) :
    fixed nil ((Tree.layer l (fun x => .ret (v x)) k).shadow ψ) = fixed nil (k.shadow (shift l v ψ)) := by
  rw [Tree.shadow, Wise.every_ret]; rfl
theorem spying_eq (t : Tree S (Asked P G) (Told P RG) Prop) {q d h} (ht : t.Caps hashing (Law.Plain oracle · 1) q d h) (L ψ)
    (φ : Option (Set (Asked P G) × List P.St) → ℝ≥0∞) :
    mean (lawWith (shade g T) ((spying t L).shadow (Unrolled.beside unflag 0 ψ)) L) (fun r => φ r.1) =
      mean (fixed nil ((Puncture.report (stillHost g T false) (Hits g) none' t L).shadow ψ)) φ := by
  induction t generalizing q d h L ψ with
  | ret => exact (mean_pure ..).trans (mean_pure ..).symm
  | draw ω k ih => simp only [spying, Puncture.report, Tree.shadow, lawWith, fixed, mean_bind]; exact mean_congr _ fun b hb => ih b (ht b hb) ..
  | ask c k ih =>
    rw [spying, Puncture.report, shadow_after, lawWith_bind, shade_probe, PMF.pure_bind]
    by_cases a : Hits g L c
    · simp only [a, decide_true, if_true]; exact (mean_pure ..).trans (mean_pure ..).symm
    · simp only [a, decide_false, Bool.false_eq_true, if_false, none', shadow_after, lawWith_bind, shade_guard, PMF.pure_bind]
      exact ih _ (ht.2 _) ..
  | act m op k ih =>
    simp only [spying, Puncture.report, Tree.shadow, lawWith, fixed, mean_bind, Unrolled.born_widen, Unrolled.widen_mulVec]
    exact mean_congr _ fun o _ => ih o (ht.2 o) ..
  | layer l f k ih =>
    have M (y : S.Basis) : Puncture.Meets (Hits g L) l f y ↔ bits l (fun x => flagOf g L (f x)) y ≠ 0 := by
      simp only [Puncture.Meets, Ne, funext_iff, bits, flagOf, Pi.zero_apply, not_forall]
      exact exists_congr fun u => by by_cases a : u ∈ l <;> simp [a]
    have e : Puncture.Meets (none' L) l f = fun _ => False := funext fun z => by simp [Puncture.Meets, Asks]
    rw [spying, Puncture.report, lawWith_layer (S := flagged S) (f := fun x => flag L (f x)) (v := fun x => (0, flagOf g L (f x))) fun x => law_flag g T L (f x), shift_mark, e]
    simp only [Tree.shadow.eq_4, lawWith, fixed, mean_bind]
    have born' : born (test (fun z => (unflag z).2 ≠ 0) fun _ => False) (marked l (fun x => flagOf g L (f x)) ψ) =
        born (test (Puncture.Meets (Hits g L) l f) fun _ => False) ψ := by simp only [born, test_marked _ _ _ M, mass_marked]
    rw [born']
    refine mean_congr _ fun o _ => ?_
    rw [lawWith_layer (S := flagged S) (f := fun x => flag L (f x)) (v := fun x => (0, flagOf g L (f x))) fun x => law_flag g T L (f x), test_marked _ _ _ M, shift_clear]
    match o with
    | 0 =>
      dsimp only
      rw [lawWith_layer (S := flagged S) (v := fun x => (val (ansAt g T false L) (f x), 0)) fun x => by
        rw [lawWith_map, (routine g T (ht.1 x) L).1, PMF.pure_map], shift_plain, funext fun x => (routine g T (ht.1 x) L).2, fixed_layer]
      exact ih ht.2.2.2 ..
    | 1 => simp only [Tree.shadow, lawWith, fixed, mean_bind, Unrolled.born_widen, mean_pure]
    | 2 => exact (mean_pure ..).trans (mean_pure ..).symm
theorem extract_eq (t : Tree S (Asked P G) (Told P RG) Prop) {q d h} (ht : t.Caps hashing (Law.Plain oracle · 1) q d h) (b L i ψ)
    (φ : Option (Set (Asked P G) × List P.St) → ℝ≥0∞) :
    mean (lawWith (shade g T) ((Puncture.extract guard none' hashing b t L i).shadow ψ) L) (fun r => φ r.1) =
      mean (fixed nil ((Puncture.extract (stillHost g T false) none' hashing b t L i).shadow ψ)) φ := by
  induction t generalizing q d h L i ψ with
  | ret => exact (mean_pure ..).trans (mean_pure ..).symm
  | draw ω k ih => simp only [Puncture.extract, Tree.shadow, lawWith, fixed, mean_bind]; exact mean_congr _ fun b hb => ih b (ht b hb) ..
  | ask c k ih =>
    rw [Puncture.extract, Puncture.extract]
    split
    · exact (mean_pure ..).trans (mean_pure ..).symm
    · simp only [none', if_false, shadow_after, lawWith_bind, shade_guard, PMF.pure_bind]
      exact ih _ (ht.2 _) ..
  | act m op k ih => simp only [Puncture.extract, Tree.shadow, lawWith, fixed, mean_bind]; exact mean_congr _ fun o _ => ih o (ht.2 o) ..
  | layer l f k ih =>
    rw [Puncture.extract, Puncture.extract]
    split
    · simp only [Tree.shadow, lawWith, fixed, mean_bind, mean_pure]
    simp only [Tree.shadow.eq_4, lawWith, fixed, mean_bind]
    refine mean_congr _ fun o _ => ?_
    match o with
    | 0 =>
      show mean (lawWith _ ((Tree.layer ..).shadow _) _) _ = mean (fixed _ ((Tree.layer ..).shadow _)) _
      rw [lawWith_layer (v := fun x => val (ansAt g T false L) (f x)) fun x => by
        rw [lawWith_map, (routine g T (ht.1 x) L).1, PMF.pure_map], funext fun x => (routine g T (ht.1 x) L).2, fixed_layer]
      exact ih ht.2.2.2 ..
    | 1 => exact (mean_pure ..).trans (mean_pure ..).symm
    | 2 => exact (mean_pure ..).trans (mean_pure ..).symm
end Vrf.Vole.Cipher
