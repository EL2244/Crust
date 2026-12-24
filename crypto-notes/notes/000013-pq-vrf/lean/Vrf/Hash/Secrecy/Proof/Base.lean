import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Delay.Main
import Vrf.Hash.Proof.Schemes
import Vrf.Core.Statement.Laws
import Quantum.Lift.Proof.Layers
/-! # Tools: numbered trees, many keys, and from a layout to the claims -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Quantum Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X ι τ Y N β : Type}

theorem node_heap {par : N → N → N} {leaf val : ℕ → N} {h : ℕ} (hp : ∀ k, k ≠ 0 → k < 2 ^ h → val k = par (val (2 * k)) (val (2 * k + 1)))
    (hl : ∀ c < 2 ^ h, leaf c = val (2 ^ h + c)) (l i : ℕ) (a : l ≤ h) (b : i < 2 ^ (h - l)) :
    nodeI (fun _ _ => par) leaf l i = val (2 ^ (h - l) + i) := by
  induction l generalizing i with
  | zero => exact hl i b
  | succ l ih =>
    have e : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ', show h - (l + 1) + 1 = h - l by omega]
    have : 2 ^ (h - l) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [nodeI_succ, ih _ (by omega) (by omega), ih _ (by omega) (by omega), hp (_ + i) (by omega) (by omega), e]
    congr 2 <;> ring
theorem siblings_heap {par : N → N → N} {leaf val : ℕ → N} {h : ℕ}
    (hp : ∀ k, k ≠ 0 → k < 2 ^ h → val k = par (val (2 * k)) (val (2 * k + 1))) (hl : ∀ c < 2 ^ h, leaf c = val (2 ^ h + c))
    {c} (hc : c < 2 ^ h) : siblingsI (fun _ _ => par) leaf h c = (List.range h).map fun l => val (2 ^ (h - l) + ((c / 2 ^ l) ^^^ 1)) := by
  rw [siblingsI_eq]
  refine List.map_congr_left fun l hl' => node_heap hp hl _ _ (List.mem_range.1 hl').le (Nat.xor_lt_two_pow ?_ ?_)
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (List.mem_range.1 hl').le]; exact hc
  · exact Nat.one_lt_two_pow (by have := List.mem_range.1 hl'; omega)
theorem ix_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ix a = ix b) : a = b := by
  have := congrArg Fin.val h
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

variable [Fintype Y] [Nonempty Y]
theorem unif_comp [Fintype ι] [Fintype τ] (a : τ → ι) (ha : Injective a) : (unif (ι → Y)).map (· ∘ a) = unif (τ → Y) := by
  refine ext_mean fun φ => ?_
  let E := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range a) fun _ => Y).trans
    (Equiv.prodCongr ((Equiv.ofInjective a ha).symm.arrowCongr (Equiv.refl Y)) (Equiv.refl _))
  rw [Common.mean_map, show (fun s : ι → Y => φ (s ∘ a)) = fun s => φ (E s).1 from rfl, mean_unif_congr E fun x => φ x.1, mean_unif_prod]
  simp only [Common.mean_const]
theorem fixed_each {V : X → Type} (g : (x : X) → V x) {P : Y → Prog X V β} {f : Y → β} (h : ∀ y, fixed g (P y) = .pure (f y)) (n : ℕ) :
    fixed g (each n fun _ => sample (unif Y) >>= P) = (unif (Fin n → Y)).map (f ∘ ·) := by
  rw [unif_pi]
  induction n with
  | zero => exact (congrArg PMF.pure (Subsingleton.elim ..)).trans (PMF.pure_map (f ∘ ·) Fin.elim0).symm
  | succ n ih =>
    rw [each, fixed_bind, fixed_bind, show fixed g (sample (unif Y)) = unif Y from PMF.bind_pure _]
    simp only [fixed_bind, ih, h, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine congrArg _ (funext fun y => Eq.trans ?_ (PMF.map_bind ..).symm)
    refine congrArg _ (funext fun w => ?_)
    refine Eq.trans ?_ (PMF.pure_map ..).symm
    exact congrArg PMF.pure (Fin.comp_cons f y w).symm
theorem fixed_keys [Fintype ι] {V : X → Type} (g : (x : X) → V x) {P : Y → Prog X V β} {f : Y → β} (h : ∀ y, fixed g (P y) = .pure (f y))
    {n : ℕ} (a : Fin n → ι) (ha : Injective a) :
    fixed g (each n fun _ => sample (unif Y) >>= P) = (unif (ι → Y)).map fun z u => f (z (a u)) := by
  have : (unif (ι → Y)).map (· ∘ a) = unif (Fin n → Y) := by convert unif_comp (Y := Y) a ha
  rw [fixed_each g h, ← this, PMF.map_comp]; rfl

theorem plays_answers {Q : Type} {R : Q → Type} (H : Laws.DeltaHides) (S : System Q R) (μ b) {A : S.Tester} {q d h : ℕ}
    (u : Plays Sum.isLeft q d h A) : Plays Sum.isLeft q d h ((S.answers μ b).run A) := by
  obtain ⟨B, c, e⟩ := u
  obtain ⟨w, s⟩ := (((H Q R S μ).2 b).2.2 B).2 q d h c
  obtain ⟨m, t⟩ := Lifting.trims _ _ _ _ _ _ _ q d _ True w
  rw [Nat.zero_add] at m t
  exact ⟨_, m, fun i => Prog.Same.trans (Prog.Same.right _ fun y =>
    Prog.Same.left (Prog.Same.serve (e y.1) _ _) _) (Prog.Same.trans (s i) (t i))⟩
theorem secret_of (H : Laws.DeltaHides) {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] [Fintype ι] (Λ : Layout S ι) {ε δ}
    (ok : Λ.F.Ok ε δ) (fit : Λ.Fits) : Secret Λ.sim δ ε := by
  obtain ⟨a, b⟩ := simulates.2.1 _ _ _ S Λ ε δ ok fit
  have c A q d h (u : Plays Sum.isLeft q d h A) : Λ.sim.delta (rom X) (fun _ => unif S.Out) A ≤ 2 * √(q * d * δ) + h * δ + ε :=
    add_assoc _ _ ε ▸ (b A q d h u).1
  refine ⟨a, fun A q d h u => ⟨b A q d h u, c A q d h u⟩, fun A q d h u => ((H _ _ S _).1 Λ.sim _ A).trans ?_⟩
  linarith [c _ q d h (plays_answers H S (fun _ => unif S.Out) true u), c _ q d h (plays_answers H S (fun _ => unif S.Out) false u)]
theorem only_true {K Q : Type} {R : Q → Type} (A : K → Prog Q R Prop) : only (fun _ => True) A = A :=
  funext fun k => by simp only [only, true_and]; exact id_map _
theorem answers_only {Q : Type} {R : Q → Type} (S : System Q R) (μ b C) (A : S.Tester) :
    (S.answers μ b).run (only C A) = only C ((S.answers μ b).run A) := funext fun k => by
  show ((C k ∧ ·) <$> A k).serve (S.answers μ b).host _ >>= _ = (C k ∧ ·) <$> ((A k).serve (S.answers μ b).host _ >>= _)
  rw [Delay.serve_map, bind_map_left, _root_.map_bind]
  exact bind_congr fun r => congrArg pure (propext and_assoc)
theorem secretOn_of (H : Laws.DeltaHides) {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] [Fintype ι] (Λ : Layout S ι)
    {ε δ₀ δ} (C) (ok : Λ.F.Ok ε δ₀) (hid : Λ.F.Hidden (fun v => C (Λ.pub v)) δ) (fit : Λ.Fits) : SecretOn Λ.sim C δ ε := by
  have b := simulates.2.2 _ _ _ S Λ ε δ₀ δ C ok hid fit
  have c A q d h (u : Plays Sum.isLeft q d h A) :
      Λ.sim.delta (rom X) (fun _ => unif S.Out) (only C A) ≤ 2 * √(q * d * δ) + h * δ + ε := add_assoc _ _ ε ▸ (b A q d h u).1
  refine ⟨still, fun A q d h u => ⟨b A q d h u, c A q d h u⟩, fun A q d h u => ((H _ _ S _).1 Λ.sim _ _).trans ?_⟩
  rw [answers_only, answers_only]
  linarith [c _ q d h (plays_answers H S (fun _ => unif S.Out) true u), c _ q d h (plays_answers H S (fun _ => unif S.Out) false u)]
theorem Secret.on {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] {M : S.Sim} {δ ε : ℝ} (h : Secret M δ ε) :
    SecretOn M (fun _ => True) δ ε := ⟨h.still, by simpa only [only_true] using h.ideal, by simpa only [only_true] using h.tested⟩
theorem figures_of {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] {M : S.Sim} {C} {ε ε' : ℝ}
    (h : SecretOn M C (1 / 2 ^ 128) ε) (l : ε ≤ ε') : Figures M ε' C := by
  refine ⟨h.still, fun A q u => (h.ideal A 0 0 q ((playsAll ..).1 A q u)).2.trans (by simp; linarith), fun A q c u => ?_⟩
  refine (h.ideal _ q q c ((playsAll ..).2 A q q c u)).2.trans ?_
  rw [show (q : ℝ) * q * (1 / 2 ^ 128) = (q / 2 ^ 64) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have : (0 : ℝ) ≤ c := c.cast_nonneg
  linarith
end Vrf.Hash.Secrecy
