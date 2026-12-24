import Vrf.Qrom.Rerand
/-! # Witnesses and controls for rerandomisation

In the toys the value is 0 modulo 16, a request shows it, and the player says whether it got 0. So it wins the real game
always and the ideal game with chance 1/16. -/
noncomputable section
namespace Vrf.Qrom.Rerand.Witness
open Classical Common Quantum Vrf.Core
open scoped ENNReal

section
variable (m : ℕ) (noise : PMF (Fin m → ZMod 16)) (near : ZMod 16 → ZMod 16 → Prop) (fragile : ZMod 16 → Prop)
abbrev toy : Setting := {
  K := Unit, I := Unit, B := Unit, V := ZMod 16, C := Unit, Y := Unit, W := ZMod 16, X := Unit, Z := ZMod 16, m, near
  χ := noise.map ((), (), ·), μ := pure (), dot _ := 0, hash _ := id, guess _ := Prod.snd, value _ _ := 0
  g _ _ := id, fragile _ _ := fragile }
abbrev None : Empty → Type := fun _ => Unit
def asker : (toy m noise near fragile).Player None := fun _ => .ask (.inr (.request ())) fun z => .ret (z = 0)
/-- The player fits with one request, and gains 15/16, which is more than the price of the leftover hash at ten samples. -/
def Gains : Prop := let S := toy m noise near fragile; let D := asker m noise near fragile
  (∀ all, S.Fits D (fun _ => true) all 0 0 0 1) ∧ S.Requests D 1 ∧ S.real .closed D - S.ideal .closed D = 15 / 16 ∧
    (m = 10 → 2 * loss 0 0 0 1 S.leftover ≤ 1 / 4)
/-- One request in superposition. -/
def once : (toy m noise near fragile).Circuit None :=
  ⟨{ X := Unit, V := ZMod 16, W := Unit, K := 1 }, Pi.single (fun _ => (), 0, ()) 1, fun _ =>
    .layer Finset.univ (fun _ => .ask (.inr (.request ())) .ret) (.ret True)⟩
end
/-- No program tells the samples from uniform. -/
def Hard (S : Setting) : Prop := ∀ P, S.lwe (R := None) .closed P = 0
/-- With no noise all premises hold, and the reductions for the first sign gain at least 1/2. -/
def Met : Prop := let S := toy 10 (pure 0) Eq ⊥
  Gains 10 (pure 0) Eq ⊥ ∧ Tabled Env.closed (fun _ => true) ∧ (∀ all, S.Sound all 0) ∧ S.Rare 0 ∧ S.RareAtKeys 0 0 ∧
    ∀ stop ∈ [some True, none], 1 / 2 ≤ S.lwe .closed ((S.reduction None stop).run (asker _ _ _ _))
/-- Under uniform noise the samples are hard. The bounds then rest on `η` or `β` if all values are near and fragile, and on `τ` if
only equal values are near. If all are near and none is fragile, `steady` alone fails. If the true value alone is fragile,
`Rare` holds at 1/16 and cannot stand for `RareAtKeys`. -/
def Needed : Prop := ∀ all,
  (let S := toy 10 (unif _) ⊤ ⊤; Gains 10 (unif _) ⊤ ⊤ ∧ Hard S ∧ S.Sound all 0 ∧ S.Rare 1 ∧ S.RareAtKeys 1 0 ∧ S.RareAtKeys 0 1) ∧
  (let S := toy 10 (unif _) Eq ⊥; Gains 10 (unif _) Eq ⊥ ∧ Hard S ∧ S.Sound all 1 ∧ S.Rare 0 ∧ S.RareAtKeys 0 0) ∧
  (let S := toy 10 (unif _) ⊤ ⊥; Gains 10 (unif _) ⊤ ⊥ ∧ Hard S ∧ S.Rare 0 ∧ S.RareAtKeys 0 0 ∧ ¬ S.Sound all 1) ∧
  let S := toy 10 (unif _) (fun w _ => w = 0) (· = 0); Gains 10 (unif _) (fun w _ => w = 0) (· = 0) ∧ Hard S ∧ S.Sound true 0 ∧
    S.Rare (1 / 16) ∧ loss 0 0 0 1 (1 / 16 + S.leftover) + loss 0 0 0 1 S.leftover < 15 / 16
/-- With no sample the bounds rest on the leftover hash. -/
def NoSample : Prop := let S := toy 0 (pure 0) Eq ⊥
  Gains 0 (pure 0) Eq ⊥ ∧ Hard S ∧ (∀ all, S.Sound all 0) ∧ S.Rare 0 ∧ S.RareAtKeys 0 0
/-- `once` has the counts of one query where requests may be superposed, at no smaller count, and at none where they may not. -/
def Pinned : Prop := ∀ m noise near fragile j q d c, let S := toy m noise near fragile; let A := once m noise near fragile
  (S.Keeps A (fun _ => true) true j q d c ↔ 1 ≤ j ∧ 1 ≤ q ∧ 1 ≤ d) ∧ ¬ S.Keeps A (fun _ => true) false j q d c
/-- The premises of `Page` hold for Gaussian noise of width 1 modulo `2^20` and the top bit, with `η = 2^-9`. -/
def PageMet : Prop := let V := ZMod (2 ^ 20); let ι : (Fin 1 → ℤ) →+ V := (Int.castAddHom V).comp (Pi.evalAddMonoidHom _ 0)
  let χ : PMF (Unit × Unit × (Fin (40 + 512) → Fin 1 → ℤ)) :=
    (Subgaussian.pi fun _ : Fin (40 + 512) × Fin 1 => gauss 1).map fun e => ((), (), Function.curry e)
  let g (w : V) := decide (w.val < 2 ^ 19)
  let fragile (w : V) := w.val < 500 ∨ (2 ^ 19 - 500 ≤ w.val ∧ w.val < 2 ^ 19 + 500) ∨ 2 ^ 20 - 500 ≤ w.val
  Fintype.card (V × V) ≤ 2 ^ 40 ∧ Subgaussian.Proxy χ (fun s (i : Fin (40 + 512) × Fin 1) => s.2.2 i.1 i.2) (1 ^ 2) ∧
  (∀ w δ, ¬ fragile w → (∀ i, |(δ i : ℝ)| ≤ 20 * 1 * √((40 : ℕ) + 512)) → g (w + ι δ) = g w) ∧
  Core.mass (unif V) {w | fragile w} ≤ 1 / 2 ^ 9 ∧ g 0 ≠ g (-1)
def Claim : Prop := Met ∧ Needed ∧ NoSample ∧ Pinned ∧ PageMet ∧ Nonempty Setting ∧ ∀ S : Setting, Nonempty (S.Circuit None)

theorem law_ask (m noise near fragile ν i) : Env.closed.law ((toy m noise near fragile).play none (fun a _ => a) ν
    (asker m noise near fragile i)) True = Common.mean ν fun z => ind (z.2 = 0) := by
  rw [← mean_ind_true, Setting.play, aside_eq_low]
  refine (Common.mean_bind ..).trans ((mean_pure ..).trans ((Common.mean_map ..).trans ?_))
  exact (congrArg (Quantum.mean Env.closed.answer · () fun r => ind r.1) (low_none (fun _ : Unit => ν) (z := ())
    (fun v => .ret (v.2 = 0)) rfl)).trans ((Quantum.mean_draw ..).trans (tsum_congr fun v => congrArg _ (Quantum.mean_ret ..)))
theorem gains (m noise near fragile) : Gains m noise near fragile := by
  have calls (c : Empty ⊕ Ask Unit → Bool) (i) : Law.Calls c (asker m noise near fragile i) 1 :=
    ⟨by cases c _ <;> simp, fun _ => trivial⟩
  refine ⟨fun all i => .classical (calls _ i), calls _, ?_, fun h => ?_⟩
  · rw [Setting.real_eq, Setting.ideal_eq, mean_congr _ fun _ _ => law_ask .., mean_congr _ fun _ _ => law_ask ..]
    simp only [Setting.truth, Common.mean_map, mean_unif_prod, ind_true, Common.mean_const,
      mean_ind_eq, unif_apply]
    norm_num
  · subst h
    have : √((Fintype.card (Unit × ZMod 16) : ℝ) / 2 ^ 10) ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by simp; norm_num⟩
    simp only [loss, Setting.leftover, zero_mul, Real.sqrt_zero]; linarith
theorem mass_none {α : Type} (p : PMF α) {T : Set α} (h : ∀ a ∈ p.support, a ∉ T) : Core.mass p T ≤ 0 :=
  le_of_eq (by rw [Core.mass, ← mean_ind_set, (mean_ind_eq_zero ..).2 h, ENNReal.toReal_zero])
theorem mass_one {α : Type} (p : PMF α) (T : Set α) : Core.mass p T ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using event_le_one p T)
theorem exact (m noise near fragile) : let S := toy m noise near fragile
    (unif (S.C × S.B × S.V)).map (fun u => (S.hash u.1 u.2.1, S.guess u.1 u.2)) = unif (S.Y × S.W) :=
  ext_mean fun φ => by rw [Common.mean_map, mean_unif_prod]; exact Common.mean_const (unif Unit) (Common.mean (unif (Unit × ZMod 16)) φ)
theorem rare (m noise near) : (toy m noise near ⊥).Rare 0 ∧ (toy m noise near ⊥).RareAtKeys 0 0 :=
  ⟨⟨le_rfl, fun _ _ => mass_none _ fun _ _ => id⟩, le_rfl, mass_none _ fun _ _ ⟨_, h⟩ => h.not_ge (mass_none _ fun _ _ => id)⟩
theorem clean (m all) : (toy m (pure 0) Eq ⊥).Sound all 0 := ⟨exact .., fun _ _ _ _ h _ => h, le_of_eq (by
  rw [Core.mass, ← mean_ind]
  simp [Setting.pair, Setting.noisy, Prod.snd_sum, apply_ite Prod.snd])⟩
theorem hard (m near fragile) : Hard (toy m (unif _) near fragile) := fun P => by
  rw [Setting.lwe, Common.tell, pr_draw, pr_draw, sub_eq_zero]
  simp only [mean_bind', mean_pure', Common.mean_map]
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Unit) fun _ => ZMod 16).symm, mean_unif_prod, Common.mean_comm]
  congr 3; funext b; congr 1; funext e; congr 4; funext n; simp [Setting.noisy]
theorem met : Met := by
  have tb : Tabled Env.closed fun _ => true := Puncture.tabled_still fun x => x.elim
  obtain ⟨f, r, gap, l⟩ := gains 10 (pure 0) Eq ⊥
  refine ⟨gains .., tb, clean _, (rare ..).1, (rare ..).2, fun stop hs => ?_⟩
  replace l := l rfl
  rcases List.mem_pair.1 hs with rfl | rfl
  · have := (classical _ _ _ _ _ _ _ _ _ _ tb (f _) 0 0 1 (clean ..) (rare ..).1 r).1
    simp only [add_zero, mul_zero, Nat.cast_zero, Nat.cast_one] at this; linarith
  · have := (abs_le.1 (superposed _ _ _ _ _ _ _ _ _ _ tb (f _) 0 0 0 (clean ..) (rare ..).2)).2
    simp only [add_zero, zero_add, Nat.cast_zero, Nat.cast_one] at this; linarith
theorem needed : Needed := fun _ =>
  ⟨⟨gains .., hard _ _ _, ⟨exact .., fun _ _ _ _ _ h => (h trivial).elim, mass_none _ fun _ _ h => h trivial⟩,
      ⟨zero_le_one, fun _ _ => mass_one ..⟩, ⟨zero_le_one, mass_none _ fun _ _ ⟨_, h⟩ => h.not_ge (mass_one ..)⟩, le_rfl, mass_one ..⟩,
    ⟨gains .., hard _ _ _, ⟨exact .., fun _ _ _ _ h _ => h, mass_one ..⟩, rare ..⟩,
    ⟨gains .., hard _ _ _, (rare ..).1, (rare ..).2, fun h => absurd (h.steady () () 0 1 trivial id) (by decide)⟩,
    gains .., hard _ _ _, ⟨exact .., fun _ _ _ _ h n => (n h).elim, mass_none _ fun _ _ h => h rfl⟩,
    ⟨by norm_num, fun _ _ => le_of_eq (by rw [Core.mass, ← mean_ind, mean_ind_eq, unif_apply]; simp)⟩, by
      have := (gains 10 (unif _) (fun w _ => w = 0) (· = 0)).2.2.2 rfl
      simp only [loss, zero_mul, Real.sqrt_zero] at this ⊢; linarith⟩
theorem noSample : NoSample := ⟨gains .., fun P => by
  rw [Setting.lwe, Common.tell, pr_draw, pr_draw, sub_eq_zero]
  exact congrArg _ ((mean_congr _ fun s _ => by rw [Subsingleton.elim s ((), Fin.elim0)]).trans ((Common.mean_const ..).trans
    ((mean_congr _ fun s _ => by rw [Subsingleton.elim s ((), Fin.elim0)]).trans (Common.mean_const ..)).symm)), clean _, rare ..⟩
theorem pinned : Pinned := fun m noise near fragile j q d c =>
  ⟨⟨fun h => ⟨((h.1.2 ()).1 ()).2.1, (h.1.2 ()).2.1, (h.1.2 ()).2.2.1⟩, fun h => ⟨⟨by
      simp [once, Quantum.mass, Pi.single_apply, apply_ite norm]; exact Finset.mem_univ _, fun _ => ⟨fun _ => ⟨rfl, h.1, fun _ => trivial⟩, h.2.1,
      h.2.2, trivial⟩⟩, fun _ => Live.all _ fun _ => trivial⟩⟩, fun h => by simpa [Setting.marks] using ((h.1.2 ()).1 ()).1⟩
theorem pageMet : PageMet := by
  unfold PageMet
  intro V ι χ g fragile
  refine ⟨by simp [V], fun a => (Common.mean_map ..).trans_le ((Subgaussian.proxy_gauss one_pos).pi a), fun w δ f h => ?_, ?_, by decide⟩
  · have r : √(((40 : ℕ) : ℝ) + 512) ≤ 25 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have b : |δ 0| ≤ 500 := by exact_mod_cast (h 0).trans (by linarith : _ ≤ (500 : ℝ))
    have e : ((w + ι δ).val : ℤ) = (w.val + δ 0) % (2 ^ 20 : ℕ) := by
      rw [← ZMod.val_intCast]; simp [ι]
    have := w.val_lt
    simp only [g, fragile, abs_le, decide_eq_decide] at *
    omega
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind_set ..).ge.trans ((mean_unif_set _ 2000 ?_).trans ?_))
    · refine (Set.encard_le_encard_of_injOn (f := ZMod.val) (t := ↑(Finset.range 500 ∪ Finset.Ico (2 ^ 19 - 500) (2 ^ 19 + 500) ∪
        Finset.Ico (2 ^ 20 - 500) (2 ^ 20))) (fun w h => ?_) (ZMod.val_injective _).injOn).trans ?_
      · have := w.val_lt
        replace h : fragile w := h
        simp only [fragile, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at *
        omega
      · rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Finset.card_union_le ..).trans ((Nat.add_le_add_right (Finset.card_union_le ..) _).trans (by simp))
    · rw [ZMod.card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem claim : Claim := ⟨met, needed, noSample, pinned, pageMet, ⟨toy 0 (pure 0) Eq ⊥⟩, fun _ => ⟨⟨bare, fun _ => 1, fun _ => .ret True⟩⟩⟩
end Vrf.Qrom.Rerand.Witness
