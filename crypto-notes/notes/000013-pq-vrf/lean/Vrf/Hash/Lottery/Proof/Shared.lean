import Vrf.Hash.Lottery.Proof.Lose
/-! # Two pairs of key and account -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function Terms
open scoped ENNReal
variable {X : Type} (e : Point Node Node Draw ↪ X) (φ : Node → Fin 2 → Node × Node)
abbrev two (_ : Entry 2 Unit) : PMF Beacons := twoBeacons default
theorem calls_paired : Law.Calls Sum.isLeft (paired e φ) 64 := by
  rw [← one_mul 64]
  refine Hop.calls_via (c := Sum.isLeft) (Law.calls_map.2 (calls_chooser e plain fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩)) ?_
  rintro (x | f) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem late_paired (last : Entry 2 Unit × Beacons → Ticket → Program X Node Prop) : late two last (paired e φ) =
    late twoBeacons (fun f σ => last ((φ (f.1.1 0).1, ()), f.2) σ.2) (chooser e plain) := by
  let abs : Option (Entry 1 Unit × Beacons) → Option (Entry 2 Unit × Beacons) := Option.map fun f => ((φ (f.1.1 0).1, ()), f.2)
  rw [late, late, paired, Common.serve_via]
  erw [← serve_abs abs (h := register twoBeacons) (s := none) ?_, serve_map, bind_map_left, bind_map_left]
  · refine congrArg (fun p => pr (random p) id) (congrArg _ (funext fun ⟨_, s⟩ => ?_))
    cases s <;> rfl
  · rintro (x | f) (_ | s) <;> simp [Prog.serve, register, abs, Law.map_eq, Prog.pure_eq, Prog.bind, call, sample, twoBeacons]
/-- The last step matters only on what the owner registers. -/
theorem late_chooser {var} {last last' : Entry 1 Unit × Beacons → Bool × Ticket → Program X Node Prop}
    (h : ∀ H pk β σ, fixed H (last ((fun _ => (pk, 0), ()), β) σ) = fixed H (last' ((fun _ => (pk, 0), ()), β) σ)) :
    late twoBeacons last (chooser e var) = late twoBeacons last' (chooser e var) := by
  have k (H seed) : fixed H (after e var last seed) = fixed H (after e var last' seed) := by
    rw [after, after, fixed_seq, fixed_seq, fixed_rest, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun β => h H _ β _)
  rw [late_eq, late_eq, pr_mean, pr_mean]
  refine congrArg _ (le_antisymm (random_le fun H => ?_) (random_le fun H => ?_)) <;> simp only [fixed_seq, k] <;> exact le_rfl
theorem late_sample {var} (q : PMF Prop) : late twoBeacons (fun _ _ => sample q) (chooser e var) = pr q id := by
  rw [late_eq, pr_mean, pr_mean, random_factor e (F := fun _ => q) fun H => ?_, Common.mean_const]
  rw [fixed_seq, fixed_sample]
  refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const ..)
  rw [after, fixed_seq, fixed_rest, PMF.bind_map]
  exact (congrArg _ (funext fun β => fixed_sample ..)).trans (PMF.bind_const ..)
/-- The ideal chance of a pattern on two different pairs. -/
theorem allowed_paired (W : Pattern 2 Unit) (E : List Candidate → List Candidate → Prop)
    (h : ∀ pk β (L : Fin 2 → List Candidate), (Injective (φ pk) ∧ ∃ w, W ((φ pk, ()), β) w ∧ ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ L z.1.1) ↔ E (L 0) (L 1)) :
    (small 2 half).allowed two W (paired e φ) =
      (mean (small 2 half).lottery fun a => mean (small 2 half).lottery fun b => ind (E a b)).toReal := by
  rw [Terms.allowed, late_paired, late_chooser e (last' := fun _ _ =>
    sample ((each 2 fun _ => (small 2 half).lottery).map fun L => E (L 0) (L 1))) fun H pk β σ => ?_, late_sample, pr_mean]
  · simp only [each, mean_bind', Common.mean_map, mean_pure', id]; rfl
  · rw [fixed_map, fixed_sample, fixed_sample]
    exact congrArg (PMF.map · _) (funext fun L => propext (h pk β L))
/-- A check of two pairs that passes just when the owner's ticket does. -/
theorem steers_paired {V : Entry 2 Unit × Beacons → Ticket → Program X Node Prop}
    (h : ∀ H pk β π, fixed H (V ((φ pk, ()), β) π) = .pure ((small 2 half).verify (M := Id) (H ∘ e) pk 0 β (1 : Fin 2) half π ≠ none)) :
    1 / 2 - 2 ^ (-200 : ℤ) ≤ late two V (paired e φ) := by
  have := (abs_le.1 (fair X e).2).1
  refine le_trans (by linarith) (le_of_eq (b := _) ?_ : steersWith twoBeacons slotOne (checkWith e plain) (chooser e plain) ≤ _)
  rw [late_paired, steersWith, Bias.steers]
  refine late_chooser e fun H pk β σ => ?_
  rw [h, checkWith, fixed_map, fixed_map, fixed_verify, PMF.pure_map, PMF.pure_map]
  refine congrArg _ (propext ?_)
  have k (f : Entry 1 Unit × Beacons) (v : Option Node) :
      Holds (fun l => Injective f.1.1 ∧ slotOne f l) (v.map ((0, 1), ·)).toList ↔ v ≠ none := by
    cases v with
    | none => exact ⟨fun ⟨_, ⟨_, y, k⟩, a⟩ => by simp [k] at a, fun k => (k rfl).elim⟩
    | some y => exact ⟨fun _ => nofun, fun _ => ⟨_, ⟨fun _ _ _ => Subsingleton.elim .., y, rfl⟩, List.Subset.refl _⟩⟩
  exact k _ _
theorem fixed_both (drawn : Node → Node) (b : Node) (h0 : drawn 0 = 0) (hb : drawn b = 0) (P : Prop) (hP : P) (H : X → Node) (pk β π) :
    let f : Entry 2 Unit × Beacons := ((![(pk, 0), (pk, b)], ()), β)
    fixed H (Holds (fun l => P ∧ bothWin f l) <$> checkBoth e drawn f π) =
      .pure ((small 2 half).verify (M := Id) (H ∘ e) pk 0 β (1 : Fin 2) half π ≠ none) := by
  intro f
  rw [fixed_map, checkBoth, fixed_accepted, PMF.pure_map]
  refine congrArg _ (propext ?_)
  simp only [acceptedI, f, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, h0, hb]
  have k (v : Option Node) : Holds (fun l => P ∧ bothWin f l) [v.map ((0, 1), ·), v.map ((1, 1), ·)].reduceOption ↔ v ≠ none := by
    cases v with
    | none => exact ⟨fun ⟨_, ⟨_, y, z, k⟩, a⟩ => by simp [k] at a, fun k => (k rfl).elim⟩
    | some y => exact ⟨fun _ => nofun, fun _ => ⟨_, ⟨hP, y, y, rfl⟩, List.Subset.refl _⟩⟩
  exact k _
theorem zero_ne : (0 : Node) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
theorem pair_of {α : Type} {a b : α} (h : a ≠ b) : Injective ![a, b] := by
  intro i j k; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd k h | exact absurd k.symm h
theorem twins_inj (pk : Node) : Injective ![(pk, (0 : Node)), (pk, 1)] := pair_of fun h => zero_ne (congrArg Prod.snd h)
theorem twins_eq (pk : Node) : ¬ Injective ![(pk, (0 : Node)), (pk, 0)] := fun h => absurd (@h 0 1 rfl) (by decide)
theorem allowed_twins : (small 2 half).allowed two bothWin (twins e 1) = 1 / 4 := by
  rw [twins, allowed_paired e _ _ (fun a b => (∃ y n, ⟨1, n, y⟩ ∈ a) ∧ ∃ y n, ⟨1, n, y⟩ ∈ b) fun pk β L => ?_]
  · simp only [ind_and, Common.mean_mul, ideal_half, mean_mul_const]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  · exact ⟨fun ⟨_, _, ⟨y, z, k⟩, a⟩ => ⟨⟨y, a ((0, 1), y) (by simp [k])⟩, z, a ((1, 1), z) (by simp [k])⟩,
      fun ⟨⟨y, a⟩, z, b⟩ => ⟨twins_inj pk, _, ⟨y, z, rfl⟩, by simp [a, b]⟩⟩
theorem unnamed : 1 / 2 - 2 ^ (-200 : ℤ) ≤ steersWith two bothWin (checkBoth e fun _ => 0) (twins e 1) := by
  rw [steersWith, Bias.steers, twins]
  exact steers_paired e _ fun H pk β π => fixed_both e (fun _ => 0) 1 rfl rfl _ (twins_inj pk) H pk β π
theorem equal : 1 / 2 - 2 ^ (-200 : ℤ) ≤ Bias.steers two (checkBoth e id) bothWin (twins e 0) := by
  rw [Bias.steers, twins]
  refine steers_paired e _ fun H pk β π => ?_
  simpa only [true_and] using fixed_both e id 0 rfl rfl True trivial H pk β π
theorem equal_real : steersWith two bothWin (checkBoth e id) (twins e 0) = 0 := by
  rw [steersWith, Bias.steers, twins, late_paired, late_chooser e (last' := fun _ _ => sample (.pure False)) fun H pk β σ => ?_, late_sample]
  · simp [pr_mean]
  · rw [fixed_map, checkBoth, fixed_accepted, PMF.pure_map, fixed_sample]
    exact congrArg _ (eq_false fun ⟨_, ⟨k, _⟩, _⟩ => twins_eq pk k)
theorem equal_ideal : (small 2 half).allowed two bothWin (twins e 0) = 0 := by
  rw [twins, allowed_paired e _ _ (fun _ _ => False) fun pk β L => iff_false_intro fun k => twins_eq pk k.1]; simp
theorem loseShared : LoseShared := fun _ e =>
  ⟨fun _ => calls_paired e _, allowed_twins e, unnamed e, equal e, equal_real e, equal_ideal e⟩
end Vrf.Hash.Lottery
