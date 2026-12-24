import Vrf.Qrom.Witness.RerandPins
import Vrf.Qrom.Rerand
/-! # Rerandomisation: one plain setting with all premises, the shown value, calls below and the general bounds -/
noncomputable section
set_option exponentiation.threshold 1024
namespace Vrf.Qrom.Rerand.Witness
open Classical Common Quantum Vrf.Core
open scoped ENNReal

abbrev Big := ZMod (2 ^ 160)
/-- The setting of PageDeep: rank 2 modulo `2^160`, 992 samples, Gaussian noise of width 1 and the top bit. -/
def deep : Setting := page (m := 480 + 512) ((Int.castAddHom Big).comp (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0))
  ((unif Big).bind fun k => (Subgaussian.pi fun _ : Fin (480 + 512) × Fin 1 => gauss 1).map fun e => (k, (), Function.curry e)) (pure ())
  (fun k => (AddMonoidHom.id Big).coprod (.mulLeft k)) (fun (_ : ℕ) w => decide (w.val < 2 ^ 159))
  (fun _ w => w.val < 700 ∨ (2 ^ 159 - 700 ≤ w.val ∧ w.val < 2 ^ 159 + 700) ∨ 2 ^ 160 - 700 ≤ w.val) (20 * 1 * √((480 : ℕ) + 512))
/-- It meets all premises of Classical and Superposed at once. Their bounds then hold for each player beside each world of tables,
with `j` calls in a routine. -/
def Whole : Prop := (∀ all, deep.Sound all (1 / 2 ^ 277)) ∧ deep.Rare (1 / 2 ^ 148) ∧ deep.RareAtKeys (1 / 2 ^ 148) 0 ∧
  deep.leftover ≤ 1 / 2 ^ 257 ∧ ∀ (Q : Type) (R : Q → Type) (E : Env Q R) a (D : deep.Player R) (j q d c : ℕ), Tabled E a →
  let price (ε : ℝ) := 2 * (c * ε + 2 * √(j * q * d * ε)); let gap := deep.real E D - deep.ideal E D
  let adv stop := deep.lwe E ((deep.reduction R stop).run D); let l := deep.leftover
  (∀ n : ℕ, deep.Fits D a false j q d c → deep.Requests D n → let e := n * (1 / 2 ^ 148) + price (l + 1 / 2 ^ 277) + price l
    gap ≤ adv (some True) + e ∧ -gap ≤ -adv (some False) + e) ∧
  (deep.Fits D a true j q d c → |gap - adv none| ≤ price (1 / 2 ^ 148 + l + 1 / 2 ^ 277) + price l)
/-- The real game shows the value that is drawn with the key, and the ideal game a draw of `μ`. Calls below reach `E` in both games. -/
def Sees : Prop := ∀ (S : Setting) (Q : Type) (R : Q → Type) (E : Env Q R) (p : S.I → Prog Q R Prop),
  let D : S.Player R := fun i => (p i).via fun y => call (R := Two R S.Reply) (.inl y)
  S.real E D = E.Pr (sample S.χ >>= fun s => p s.2.1) ∧ S.ideal E D = E.Pr (sample S.μ >>= p)
/-- Each reduction around a circuit for this setting has its slots, layers and classical calls, and one private call for a call. -/
def Costs : Prop := ∀ (Q : Type) (R : Q → Type) a all stop (A : deep.Circuit R) (q d c : ℕ), (all = true → stop = none) →
  deep.Keeps A a all 1 q d c → (A.through (deep.reduction R stop)).Within Sum.isRight (Reads (Sum.elim a fun _ => true) Sum.isRight · 1) q d c
/-- The reduction reads its samples through the subset sum of one cell alone, and ends with the player's verdict or the stop value. -/
def Repeats : Prop := ∀ (S : Setting) (Q : Type) (R : Q → Type) stop t a x b, let L := S.reduction R stop
  let cell := call (R := Two R fun _ => S.Cell) (.inr x)
  L.last a (t, False) = pure a ∧ L.last a (t, True) = pure (stop.getD a) ∧ (∀ i, L.first (i, t) = pure (i, t, False)) ∧
  L.host (.inr (.hash x)) (t, b) = (fun u => ((S.pair t u).1, t, b)) <$> cell ∧ L.host (.inr (.request x)) (t, b) = (fun u =>
    (S.g x (S.pair t u).1 (S.pair t u).2, t, if stop = none then b else b ∨ S.fragile x (S.pair t u).1 (S.pair t u).2)) <$> cell
def SettingClaim : Prop := Whole ∧ Sees ∧ Costs ∧ Repeats

theorem left (S : Setting) (L : ℕ) (hL : Fintype.card (S.B × S.V) ≤ 2 ^ L) (hm : S.m = L + 512) : S.leftover ≤ 1 / 2 ^ 257 := by
  have : (Fintype.card (S.B × S.V) : ℝ) / 2 ^ S.m ≤ (1 / 2 ^ 256) ^ 2 := by
    rw [hm, div_le_iff₀ (by positivity), pow_add, mul_left_comm]
    exact le_trans (b := 2 ^ L) (by exact_mod_cast hL) (le_of_eq (by norm_num))
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, this⟩) two_pos.le).trans_eq (by norm_num)
theorem whole : Whole := by
  obtain ⟨n, h, st, rare, -⟩ := pageDeep
  have e : (20 * 1 * √((480 : ℕ) + 512) : ℝ) = 20 * 1 * √((480 + 512 : ℕ) : ℝ) := by rw [Nat.cast_add]; rfl
  have sound (all) : deep.Sound all (1 / 2 ^ 277) := by
    unfold deep; rw [e] at st ⊢
    exact page_sound (by norm_num) one_pos (by norm_num) h (fun _ => st) all
  have r : deep.Rare (1 / 2 ^ 148) := ⟨by positivity, fun _ _ => rare⟩
  have k : deep.RareAtKeys (1 / 2 ^ 148) 0 := ⟨by positivity, mass_none _ fun s _ ⟨x, hx⟩ => hx.not_ge (le_trans (le_of_eq (by
    rw [Core.mass, Core.mass, ← unif_hom ((AddMonoidHom.id Big).coprod (.mulLeft s.1)) fun v => ⟨(v, 0), by simp⟩,
      PMF.toOuterMeasure_map_apply]; rfl)) rare)⟩
  refine ⟨sound, r, k, ?_, fun Q R E a D j q d c hE => ⟨fun n f v => ?_, fun f => ?_⟩⟩
  · exact left deep 480 n rfl
  · have := main.2.1 deep Q R E a D j q d c hE f _ _ n (sound _) r v
    exact ⟨this.1, (neg_sub _ _).trans_le this.2⟩
  · exact (main.2.2.1 deep Q R E a D j q d c hE f _ _ 0 (sound _) k).trans_eq (congrArg (· + _) (zero_add _))
theorem sees : Sees := fun S Q R E p => by
  have key {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : (x : Q ⊕ Ask S.X) → Prog (Q ⊕ Z) (Two R V) (Two R S.Reply x))
      (hf : ∀ y, f (.inl y) = call (R := Two R V) (.inl y)) (p : Prog Q R Prop) :
      aside ν ((p.via fun y => call (R := Two R S.Reply) (.inl y)).via f) = p := by
    unfold aside
    generalize (fun _ => none) = T
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      refine (congrArg (fun u => Prod.fst <$> Prog.serve _ (Prog.bind u _) T) (hf x)).trans ?_
      exact congrArg (Prog.ask x) (funext ih)
  constructor <;> refine congrArg E.Pr (congrArg _ (funext fun s => ?_)) <;> dsimp only <;> refine key _ _ ?_ (p _) <;> exact fun _ => rfl
theorem setting : SettingClaim := ⟨whole, sees, fun Q R a all stop A q d c h k => ((main.2.2.2.1 deep Q R a all stop 1 q d c h).1 A k).1,
  fun _ _ _ stop _ _ _ _ => ⟨congrArg pure (if_neg id), congrArg pure (if_pos trivial), fun _ => rfl, rfl, by cases stop <;> simp [Setting.reduction]⟩⟩
end Vrf.Qrom.Rerand.Witness
