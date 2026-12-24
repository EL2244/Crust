import NoAdvice.Method.FastTime
import NoAdvice.Circuits.Towers
import NoAdvice.Circuits.Labels
import ThreeXors.IndependentFactors.ShallowCircuit.CircuitsWithHiddenGates

/-! # The gates of the two circuits

The reduction for shifts garbles two layered circuits: one for the weak function, and one whose labels hold R of its
keys. The scheme knows only their shape. Here their gates are computed from the three objects. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical Pke.Schemes
open Pke.BiasedNoise (Layered)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n w D y g : α → ℕ}

omit [HasInput α] in
/-- A list is embedded in a longer one, with a given entry at a given place. -/
theorem exists_pointed_retraction {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (J a)]
    [∀ a, Finite (J a)] {i : ∀ a, I a} {j : ∀ a, J a} (hI : Unif.Listed e I) (hJ : Unif.Listed e J) (hi : PTime e i)
    (hj : PTime e j) (le : ∀ a, Nat.card (I a) ≤ Nat.card (J a)) : ∃ (σ : ∀ a, I a → J a) (π : ∀ a, J a → I a),
      PTime e σ ∧ PTime e π ∧ (∀ a x, π a (σ a x) = x) ∧ ∀ a, σ a (i a) = j a := by
  have nonempty (a) : Nonempty (I a) := ⟨i a⟩
  obtain ⟨σ, π, hσ, hπ, inv⟩ := hI.exists_retraction hJ le
  let swap (a) (x : J a) := if x = σ a (i a) then j a else if x = j a then σ a (i a) else x
  have twice (a x) : swap a (swap a x) = x := by grind
  exact ⟨fun a x => swap a (σ a x), fun a x => π a (swap a x), by unfold swap; ptime, by unfold swap; ptime,
    fun a x => (congrArg _ (twice ..)).trans (inv a x), fun _ => ite_eq_left rfl⟩

omit [HasInput α] in
theorem listed_points (hn : PTime e fun a => 2 ^ n a) : Unif.Listed e fun a => V (4 * n a + 3) := by
  have : PTime e n := ((PTime.const 2).log hn).congr fun _ => (Nat.log_pow one_lt_two _).symm
  exact .cube (by ptime) (((hn.two_pow_mul 4).pbound.mul (.const 8)).of_le fun _ => (pow_add ..).le)

/-- The weak function, as a layered circuit of the shape that the scheme fixes. -/
theorem function_gates (fn : HasFunction e n w D) (hn : PTime e fun a => 2 ^ n a) (hw : PTime e fun a => 2 ^ w a)
    (hD : PTime e D) : ∃ Γ : ∀ a, Layered (Fin (2 ^ w a)) (Fin (2 ^ w a)) (Fin (2 * 2 ^ w a + 2 ^ w a)),
      (∀ a, (Γ a).inp = cyclicInput (Nat.two_pow_pos _)) ∧ PTime (ext e fun _ => ℕ) (fun j => (Γ j.1).coef j.2) ∧
      SecureFunction e (fun a => Fin (4 ^ n a)) fun a (k x : V (2 ^ w a)) =>
        (Γ a).val x k (D a + 11) ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩ := by
  obtain ⟨κ, π, f, hκ, hπ, small, tower, -, secure⟩ := fn
  have wires : Unif.Listed e fun a => Fin (2 * 2 ^ w a + 2 ^ w a) := by ptime
  obtain ⟨pos, first⟩ := Reaches.first (inp := fun a => cyclicInput (Nat.two_pow_pos (w a)))
    (fun a (i : Fin (2 ^ w a)) => i) (fun a (i : Fin (2 ^ w a)) => i.castLE (Nat.le_add_left ..)) (by ptime) (by ptime)
    wires fun a => by simp only [Fintype.card_fin]; omega
  obtain ⟨-, c, hc, eq⟩ := first.tower (tower.after_affine (g := fun a (z : Fin (2 ^ w a) ⊕ Fin (2 ^ w a) → F2) =>
      (fun i => z (.inr (i.castLE (small a).1)), fun i => z (.inl (i.castLE (small a).2)))) (by ptime) (by ptime))
    (fun a => ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩) (by ptime) wires (.const 1) hD
    (fun a => by rw [Fintype.card_fin]; omega) 8
  have four : PTime e fun a => 4 ^ n a := (hn.two_pow_mul 2).congr fun _ => (pow_mul 2 2 _).symm
  refine ⟨fun a => ⟨cyclicInput (Nat.two_pow_pos _), c a⟩, fun _ => rfl, hc, ?_⟩
  refine Eq.subst (motive := SecureFunction e _) (funext fun a => funext₂ fun k x => ?_)
    ((secure.fewer (listed_points hn) (.fin four) fun a => ?_).longer (.fin four) hκ hπ hw (fun a => (small a).1)
      fun a => (small a).2)
  · rw [show D a + 11 = 1 + 1 + D a + 1 + 8 by omega]
    refine Eq.trans ?_ (eq a (x, k) ()).symm
    exact congrArg (f a · _) (funext fun i => congrArg k (Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le (small a).1)).symm))
  · simpa using (pow_mul 2 2 (n a)).ge.trans (Nat.pow_le_pow_right two_pos (show _ ≤ 4 * n a + 3 by omega))

/-- Shallow labels that are long enough for R keys, as a layered circuit of the shape that the scheme fixes. -/
theorem HasLabels.exists_gates {κ π M : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2} (labels : HasLabels e f M) (R : ℕ)
    (tower : UTower e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) D fun a => 2 ^ w a) (hκ : PTime e κ)
    (hw : PTime e fun a => 2 ^ w a) (hg : PTime e fun a => 2 ^ g a) (hD : PTime e D) (long : ∀ a, R * 2 ^ w a ≤ κ a)
    (room : ∀ a, M a + M a ≤ 2 ^ g a ∧ M a * (R * 2 ^ w a) * 8 * (2 ^ w a + 3) ≤ 2 ^ g a) :
    ∃ Γ : ∀ a, Layered (Fin (2 ^ g a)) (Fin (2 ^ g a)) (Fin (2 ^ g a * (R * 2 ^ w a + 1))),
      (∀ a, (Γ a).inp = cyclicInput (Nat.two_pow_pos _)) ∧ PTime (ext e fun _ => ℕ) (fun j => (Γ j.1).coef j.2) ∧
      HardOnAverage e (fun a (p : V (2 ^ g a) × V (2 ^ g a)) j o => (Γ a).val p.1 p.2 (D a + 11)
        (firstWires (Nat.mul_le_mul_left _ (R * 2 ^ w a).le_succ) j o)) fun _ => ⟨0, Nat.two_pow_pos _⟩ := by
  obtain ⟨Q, I, _, _, _, _, φ, v₀, hQ, hI, hv, few, shallow, hard⟩ := labels
  have fits (a) : M a ≤ 2 ^ g a := (Nat.le_add_left ..).trans (room a).1
  -- The public bits go to the places q, the hidden bits to the places σ with v₀ first, and the labels are cut.
  obtain ⟨q, hq⟩ := hQ.exists_embedding (.fin hg) fun a => by simpa using (few a).1.trans (fits a)
  obtain ⟨σ, back, hσ, hback, inv, zero⟩ := exists_pointed_retraction hI (.fin hg) hv
    (show PTime e fun a => (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ g a)) by ptime)
    fun a => by simpa using (few a).2.trans (fits a)
  obtain ⟨cut, hcut⟩ := Unif.Listed.exists_embedding (ι := fun a => Fin R × Fin (2 ^ w a)) (by ptime) (.fin hκ)
    fun a => by simpa using long a
  have := hq.unlam
  have := hcut.unlam
  have wires : Unif.Listed e fun a => Fin (2 ^ g a * (R * 2 ^ w a + 1)) := by ptime
  have narrow (a) : 2 ^ g a ≤ 2 ^ g a * (R * 2 ^ w a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  -- Level 1 collects these bits, and the levels above it compute the labels.
  obtain ⟨pos, first⟩ := Reaches.first (inp := fun a => cyclicInput (Nat.two_pow_pos (g a))) (fun a i => q a i)
    (fun a i => (σ a i).castLE (narrow a)) hq (by ptime) wires
    fun a => by simpa using (Nat.add_le_add (few a).1 (few a).2).trans ((room a).1.trans (narrow a))
  have bits := shallow.pull (e' := ext e fun a => I a × Fin R × Fin (2 ^ w a)) (fun o => ⟨o.1, o.2.1, cut o.1 o.2.2⟩)
    (by ptree)
  have split : UAffine e fun a (z : Q a ⊕ I a → F2) => (fun i => z (.inl i), fun i => z (.inr i)) := by ptime
  obtain ⟨-, c, hc, eq⟩ := first.shallow (f := f) (O' := fun a => Fin (2 ^ g a) × Fin R × Fin (2 ^ w a))
    (ψ := fun a z (o : I a × Fin R × Fin (2 ^ w a)) => φ a (fun i => z (.inl i), fun i => z (.inr i)) o.1 (cut a o.2))
    (bits.comp_affine (split.pull _ ptree_ext) (by ptime))
    tower (fun a o => (σ a o.1, o.2)) (fun a o => firstWires (Nat.mul_le_mul_left _ (R * 2 ^ w a).le_succ) o.1 o.2)
    (fun _ => firstWires_injective _) (by ptime) (by unfold firstWires; ptime) wires (.const 1) hD
    (fun a => by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact le_trans (by gcongr; exact (few a).2) ((room a).2.trans (narrow a))) 7
  refine ⟨fun a => ⟨cyclicInput (Nat.two_pow_pos _), c a⟩, fun _ => rfl, hc, ?_⟩
  -- The hint problem of this circuit is the given one under other names.
  rw [← funext zero]
  refine hard.rename _ (fun a => spread fun i => q a i) σ back (fun a L o => L (cut a o)) inv
    (fun a => law_restrict (cut a).injective) (fun a ρ x => funext₂ fun j o => ?_) hv hσ hback (by unfold spread; ptime)
  have inj := Function.LeftInverse.injective (inv a)
  have read (i) : cyclicInput (Nat.two_pow_pos (g a)) ((σ a i).castLE (narrow a)) = σ a i :=
    Fin.ext (Nat.mod_eq_of_lt (σ a i).2)
  rw [show D a + 11 = 1 + 1 + D a + 1 + 0 + 1 + 7 by omega]
  refine (eq a _ (j, o)).trans ?_
  rw [spread_eq (inv a)]
  refine (spread_eq (π := fun o => (back a o.1, o.2)) (fun o => Prod.ext (inv a o.1) rfl) _ _).trans ?_
  by_cases h : σ a (back a j) = j <;> simp [h, read, spread_apply inj, spread_apply (q a).injective]

/-- **The gates are computed** (the last part of Proposition 17.3 of the paper). From the weak function and the hint
problem, an algorithm writes two layered circuits of depth D + 11. One is a secure function with 4^n evaluation points,
and the other has a hint problem that is hard on average. -/
theorem hard_gates (R : ℕ) (fn : HasFunction e n w D) (hint : HasHint e y) (hn : PTime e fun a => 2 ^ n a)
    (hw : PTime e fun a => 2 ^ w a) (hg : PTime e fun a => 2 ^ g a) (hD : PTime e D)
    (room : ∀ a, 1 ≤ y a ∧ w a + R ≤ y a ∧ 32 * y a ≤ g a ∧ 32 * y a ≤ n a) :
    ∃ H : ∀ a, Hidden R (w a) (g a), HardGates e (fun a => (H a).circ (D a + 11)) fun a => 4 ^ n a := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨pad, padInputs, hpad, function⟩ := function_gates fn hn hw hD
  obtain ⟨κ, π, f, hκ, hπ, small, tower, prog, secure⟩ := fn
  -- For garbling, the function is given keys that are long enough to hold a label.
  have keys (a) : κ a ≤ (R + 1) * 2 ^ w a := (small a).1.trans (Nat.le_mul_of_pos_left _ R.succ_pos)
  have short (a) : (R + 1) * 2 ^ w a ≤ 2 ^ y a :=
    le_trans (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (pow (room a).2.1)
  have cast : UAffine e fun a (p : V ((R + 1) * 2 ^ w a) × V (π a)) =>
    (fun i : Fin (κ a) => p.1 (i.castLE (keys a)), fun i : Fin (π a) => p.2 (i.castLE le_rfl)) := by ptime
  have shallow := hasLabels hint (secure.longer (listed_points hn) hκ hπ hπ keys fun _ => le_rfl)
    (((prog.comp_affine cast (by ptime)).pull _ ptree_ext).ptime (by ptime) .var) (by ptime) hπ (listed_points hn)
    fun a => ⟨(room a).1, short a, (small a).2.trans (pow (by have := room a; omega)), by have := room a; omega⟩
  have sizes (a) : 2 ^ (24 * y a) + 2 ^ (24 * y a) ≤ 2 ^ g a ∧
      2 ^ (24 * y a) * (R * 2 ^ w a) * 8 * (2 ^ w a + 3) ≤ 2 ^ g a := by
    have two : 2 ≤ 2 ^ y a := pow (room a).1
    have all := pow (room a).2.2.1
    obtain ⟨h₁, h₂⟩ : R * 2 ^ w a ≤ 2 ^ y a ∧ 2 ^ w a ≤ 2 ^ y a := by have := short a; rw [add_mul] at this; omega
    rw [mul_comm, pow_mul] at all ⊢
    generalize 2 ^ y a = Y, R * 2 ^ w a = L at two all h₁ h₂ ⊢
    generalize 2 ^ w a = K at h₂ ⊢
    constructor <;> refine le_trans ?_ all <;> monomial_bound two
  obtain ⟨labels, labelInputs, hlabels, hard⟩ := shallow.exists_gates R (tower.after_affine cast (by ptime)) (by ptime)
    hw hg hD (fun _ => Nat.mul_le_mul_right _ R.le_succ) sizes
  exact ⟨fun a => ⟨labels a, pad a, labelInputs a, padInputs a⟩, hlabels, hpad, function, hard⟩

end NoAdvice
