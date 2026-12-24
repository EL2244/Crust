import Vrf.Transparency.Quantum.Proof.Modes.Top
/-! # Witnesses, controls and pins for the ideal values -/
noncomputable section
namespace Vrf.Transparency.Post.Modes
open Classical Common Vrf.Core Vrf.Qrom Fintype Function
open Vrf.Symmetric.Ideal (mean_fixed one_le)
open scoped ENNReal

/-- Which calls each mark counts. -/
def Marks : Prop := ∀ (G X Z K : Type) (g : G) (x : X) (z : Z) (k : K),
  let l : List (Tell ((G ⊕ X) ⊕ Z) X ⊕ K) := [.inl (.pass (.inl (.inl g))), .inl (.pass (.inl (.inr x))), .inl (.pass (.inr z)),
    .inl .pub, .inl (.label x), .inr k]
  l.map Prober.oracle = [true, true, true, false, false, true] ∧ l.map isTest = [false, false, false, false, false, true] ∧
  l.map isInput = [false, true, false, false, false, false] ∧ l.map isLabel = [false, false, false, false, true, false]
theorem marks : Marks := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

section
variable {G X U K F Pub Z : Type} {R : G → Type} {V : Z → Type}
/-- It takes the public key, the hash of `x` and its label, calls the permutation at `f`, tests a key, and compares. -/
def look (x : X) (k : K) (f : Pub → U → F) : Prog (DCall G X Z F K) (DReply R X U F K Pub V) Prop :=
  .ask (.inr (.inl .pub)) fun p => .ask (.inr (.inl (.pass (.inl (.inr x))))) fun u => .ask (.inr (.inl (.label x))) fun y =>
    .ask (.inl (true, f p u)) fun y' => .ask (.inr (.inr k)) fun _ => .ret (y = y')
end
/-- A program with one call of each kind meets the budget with two calls on each side and one request, and no smaller one. At
`2^64` queries in `2^40` rounds and as many requests the value is below `2^-8`. -/
def Meets : Prop := (∀ (G X U K F Pub Z : Type) (R : G → Type) (V : Z → Type) (x : X) (k : K) (f : Pub → U → F) q d,
    Budget Prober.oracle isTest isInput isLabel (look (R := R) (V := V) x k f) q d 2 q d 2 1 ∧ ∀ [Nonempty Pub] [Nonempty U] h h',
    ¬ Budget Prober.oracle isTest isInput isLabel (look (R := R) (V := V) x k f) q d h q d h' 0) ∧
  ∀ r ≤ 4, modeFigure r (work (2 ^ 64) (2 ^ 40) (2 ^ 64)) ≤ 1 / 2 ^ 8
theorem meets : Meets := by
  refine ⟨fun G X U K F Pub Z R V x k f q d => ⟨⟨(Counted.classical ?_).mono zero_le_one q.zero_le d.zero_le le_rfl,
    (Counted.classical ?_).mono zero_le_one q.zero_le d.zero_le le_rfl, ?_⟩, fun h h' b => ?_⟩, fun r hr => ?_⟩
  iterate 3 simp [look, Law.Calls, isTest, isInput, isLabel]
  · exact absurd ((b.ask.2 (Classical.arbitrary Pub)).2 (Classical.arbitrary U)).1 (by simp [isLabel])
  · have s (a b : ℝ) (h : 0 ≤ b) (e : a = b ^ 2) : √a = b := by rw [e, Real.sqrt_sq h]
    have r4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
    have w : work (2 ^ 64) (2 ^ 40) (2 ^ 64) ≤ 2 ^ 107 := by
      rw [work, s _ (2 ^ 32) (by positivity) (by norm_num), s _ (2 ^ 52) (by positivity) (by norm_num)]; norm_num
    have w0 : 0 ≤ work (2 ^ 64) (2 ^ 40) (2 ^ 64) := sq_nonneg _
    generalize work _ _ _ = W at w w0
    have a : √(16 * W / 2 ^ 128) ≤ 0.0028 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have b : (r ^ 2 * W / 2 ^ 128) ^ 3 + r ^ 2 * W / 2 ^ 184 ≤ (4 ^ 2 * 2 ^ 107 / 2 ^ 128) ^ 3 + 4 ^ 2 * 2 ^ 107 / 2 ^ 184 := by gcongr
    have c : ((4 : ℝ) ^ 2 * 2 ^ 107 / 2 ^ 128) ^ 3 + 4 ^ 2 * 2 ^ 107 / 2 ^ 184 + 1 / 2 ^ 60 ≤ 0.001 := by norm_num
    unfold modeFigure; linarith

/-- **Control.** With no key in the cipher, an even generation is told from an ideal one, and a point has two keys. -/
def Keyless : Prop := ∀ (F : Type) [Field F] [Fintype F],
  1 - 1 / card F ≤ (Ideal.ideally fun P => fresh (Alternating.labelling (S := Unit) (Ideal.keyed (K := ZMod 2) 0 0 P))
    (world (X := Unit) (.random Alternating.keyLaw) (fun _ => unif F) nothing) 0 (Ideal.fixing P (look () 0 fun p u => p.α * u + p.β))) ∧
  (Ideal.ideally fun P : Equiv.Perm F => doubles (fun (p : F × F) k => Ideal.keyed (K := ZMod 2) 0 0 P k p.1 = p.2) nothing
    (Ideal.fixing P (.ask (.inl (true, 0)) fun y => .ret [(0, y)]))) = 1
theorem ideally_ge {F : Type} [Fintype F] {f : Equiv.Perm F → ℝ} {c : ℝ} (h : ∀ P, c ≤ f P) : c ≤ Ideal.ideally f := by
  have N : (0 : ℝ) < card (Equiv.Perm F) := by exact_mod_cast card_pos
  refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ (c / card (Equiv.Perm F)) fun w _ => by gcongr; exact h w)
  simp; field_simp
theorem pr_one {Q : Type} {A : Q → Type} {E : Env Q A} (hE : Quantum.Tabled E all) {p : Prog Q A Prop} (h : ∀ g, fixed g p True = 1) :
    E.Pr p = 1 := (Proof.pr_eq hE (p' := pure True) fun g => (h g).trans (by show _ = PMF.pure True True; simp)).trans (by
  rw [Env.Pr, Env.law_pure]; simp)
theorem keyless : Keyless := by
  intro F _ _
  have tab := Proof.whole_tabled (Proof.whole_beside (Proof.whole_beside (Proof.whole_random (Alternating.keyLaw (S := Unit) (F := F)))
    (Proof.whole_random fun _ : Unit => unif F)) (Proof.whole_fixed (R := fun _ : Empty => Unit) fun _ => ())) all
  refine ⟨ideally_ge fun P => sub_le_sub (pr_one tab fun g => ?_).ge (one_le tab (by positivity) fun g => ?_), ?_⟩
  · rw [← mean_ind_true]
    refine (mean_bind ..).trans ((mean_congr _ fun k _ => (mean_bind ..).trans ((mean_congr _ fun s _ => ?_).trans (mean_const _ 1))).trans
      (mean_const _ 1))
    exact (mean_pure ..).trans (ind_pos (by simp [Alternating.labelling, label, Ideal.keyed, both]))
  · rw [← mean_ind_true]
    refine (mean_bind ..).le.trans (mean_le _ fun s _ => (mean_bind ..).le.trans (mean_le _ fun c _ => (mean_bind ..).le.trans ?_))
    refine (mean_congr _ fun y _ => mean_pure ..).le.trans ((Seal.point_le _).trans (le_of_eq ?_))
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_natCast]
  · refine le_antisymm (abs_le.1 (ideally_one fun P => abs_le.2 ⟨le_trans (by norm_num) (Env.pr_nonneg _ _),
      Env.pr_le_one _ _⟩)).2 (ideally_ge fun P => (pr_one (Proof.whole_tabled (Proof.whole_fixed _) _) fun g => ?_).ge)
    show PMF.pure _ True = 1
    exact (PMF.pure_apply_self _).symm ▸ congrArg (PMF.pure · True) (eq_true
      ⟨(0, P 0), List.mem_cons_self, 0, 1, by decide, by simp [Ideal.keyed], by simp [Ideal.keyed]⟩)

/-- **Pins.** One test gains one over the number of keys. With values that show the key, the four values of a place share it, two
places have independent keys, and a place that comes again is refused in both games. -/
def Pins : Prop := (∀ (K : Type) [Fintype K] [Nonempty K] (k : K),
    prp nothing (fun (_ : K) (x : Unit) => x) (.ask (.inr (.inr k)) fun b => .ret (b = true)) = 1 / card K) ∧
  let S := sealing (Pl := Bool) nothing (fun _ => pure 0) fun (k : ZMod 2) (_ : ZMod 2) => k
  S (.ask (.inr true) fun v => .ret (∃ y ∈ v, y 0 = y 1)) = 1 / 2 ∧
  S (.ask (.inr true) fun v => .ask (.inr false) fun w => .ret (∃ y ∈ v, ∃ z ∈ w, y 0 = z 0)) = 0 ∧
  S (.ask (.inr true) fun v => .ask (.inr true) fun w => .ret (w = none ∧ ∃ y ∈ v, y 0 = y 1)) = 1 / 2
theorem half (i j : Fin 4) (h : i ≠ j) : mean (unif (Fin 4 → ZMod 2)) (fun y => ind (y i = y j)) = 2⁻¹ := by
  rw [Qrom.Modes.unif_update i]; simp [update_of_ne h.symm, mean_ind_eq]
theorem half' (a : ZMod 2) : mean (unif (Fin 4 → ZMod 2)) (fun y => ind (a = y 0)) = 2⁻¹ := by
  rw [Qrom.Modes.unif_update 0]; simp [eq_comm (a := a), mean_ind_eq]
theorem once {β : Type} {μ : PMF β} {f : β → Prop} : nothing.Pr (.draw μ fun b => .ret (f b)) = (mean μ fun b => ind (f b)).toReal := by
  rw [Env.Pr, Env.law_fixed, ← mean_ind_true]; exact congrArg _ ((mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..))
theorem twice {β : Type} {μ : PMF β} {f : β → β → Prop} : nothing.Pr (.draw μ fun a => .draw μ fun b => .ret (f a b)) =
    (mean μ fun a => mean μ fun b => ind (f a b)).toReal := by
  rw [Env.Pr, Env.law_fixed, ← mean_ind_true]
  exact congrArg _ ((mean_bind ..).trans (mean_congr _ fun _ _ => (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)))
theorem pins : Pins := by
  refine ⟨fun K _ _ k => (congrArg₂ (· - ·) once once).trans (by simp [eq_comm (a := k), mean_ind_eq]), ?_, ?_, ?_⟩
  all_goals simp only [sealing, Prog.serve, List.not_mem_nil, if_false]
  · exact (congrArg₂ (· - ·) once once).trans (by simp [half 0 1 (by decide)]; norm_num)
  · refine (congrArg₂ (fun a b => nothing.Pr a - nothing.Pr b) (congrArg (Prog.draw _) (funext fun k => ?_))
      (congrArg (Prog.draw _) (funext fun k => ?_))).trans ((congrArg₂ (· - ·) (twice (μ := unif (ZMod 2)) (f := Eq))
      (twice (μ := unif (Fin 4 → ZMod 2)) (f := fun y z => y 0 = z 0))).trans (by
      have e (a : ZMod 2) : mean (unif (ZMod 2)) (fun b => ind (a = b)) = 2⁻¹ := by simp [eq_comm (a := a), mean_ind_eq]
      simp [half', e]))
    all_goals
      simp only [sample, Prog.bind, Functor.map, bind, pure, comp_def, List.mem_singleton, Bool.false_eq_true, if_false]
      exact congrArg (Prog.draw _) (funext fun _ => congrArg Prog.ret (by simp))
  · refine (congrArg₂ (fun a b => nothing.Pr a - nothing.Pr b) (congrArg (Prog.draw _) (funext fun k => ?_))
      (congrArg (Prog.draw _) (funext fun k => ?_))).trans ((congrArg₂ (· - ·) (once (μ := unif (ZMod 2)) (f := fun _ => True))
      (once (μ := unif (Fin 4 → ZMod 2)) (f := fun y => y 0 = y 1))).trans (by simp [half 0 1 (by decide)]; norm_num))
    all_goals
      simp only [sample, Prog.bind, Functor.map, bind, pure, comp_def, List.mem_singleton, if_true]
      exact congrArg Prog.ret (by simp)
end Vrf.Transparency.Post.Modes
