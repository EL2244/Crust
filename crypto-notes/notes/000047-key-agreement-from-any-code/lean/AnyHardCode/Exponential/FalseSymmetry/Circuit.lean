import AnyHardCode.Exponential.FalseSymmetry.Solver
import Shared.Complexity.Math.Log2
import Shared.Cryptography.Spaces

/-! # The solver as a circuit

Only the table of local symmetries calls the distinguishers. It costs `S / γ²` times a polynomial in the number of partial
maps. All the rest is polynomial in that number and in the length of the advice. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Finset MulAction LinearCode

variable (F : Type) [Field F] [Fintype F] [Coded F] {α : Type} {e : α → Tree} {n k r M Q : α → ℕ}

/-- Circuits of polynomial size can test a symmetry. -/
theorem exists_testsSymmetries (hn : PTime e n) :
    ∃ s, PBound e s ∧ ∀ a S γ, s a ≤ S → γ < 1 → TestsSymmetries F (n a) S γ := by
  have hF : PRing e fun _ => F := .const F
  obtain ⟨s, hs, agree⟩ := PDec.iff_of_alike (e := e) (Z := fun a => Mask F (n a)) (X := fun a => Code F (n a))
    (p := fun _ g y => g • y = y) (by ptime) (Mask.bounded hF hn) (bounded_subspace hF (.fin hn))
  refine ⟨s, hs, fun a S γ large small g μ ν alike fixes => by_contra fun none => ?_⟩
  exact (agree a g (P := True) (Q := False) (alike.mono large le_rfl) small (fun y hy => iff_true_intro (fixes y hy))
    fun y hy => iff_false_intro fun h => none ⟨y, hy, h⟩).1 trivial

variable [DecidableEq F]

omit [Coded F] in
theorem card_mask_le_two_pow (n : ℕ) : Nat.card (Mask F n) ≤ 2 ^ Fintype.card (Point F n × Point F n) := by
  rw [← Fintype.card_finset, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun g : Mask F n => graphOn (univ : Finset (Point F n)) (g • ·)) fun g h eq => ?_
  exact eq_of_smul_eq_smul fun p : Point F n => (graphOn_eq.1 eq).2 p (mem_univ p)

/-- For a gap of `2^(-r)`, an estimate takes `4^r` times polynomially many samples. -/
theorem exists_sample_count {I B s : α → ℕ} (hI : PBound e I) (hB : PBound e B) (hs : PBound e s) (hr : PBound e r)
    (pos : ∀ a, 0 < I a) : ∃ t, PBound e t ∧ ∀ a, ∃ b : ℕ, (B a + 1 : ℝ) ≤ 2 ^ b * (1 / 2 ^ r a / (2 * I a)) ^ 2 ∧
      ∀ S, I a * (16 * I a ^ 3 * 2 ^ b * (S + s a + (b + 5) ^ 2)) ≤ (S + 1) * 4 ^ r a * t a := by
  choose c enough few using fun a => exists_lt_two_pow_le (x := (B a + 1) * (2 * I a) ^ 2) (by positivity [pos a])
  have power : PBound e fun a => 2 ^ c a := .of_le (by ptime [PBound.pow]) few
  have hc : PBound e c := power.of_le fun _ => Nat.lt_two_pow_self.le
  refine ⟨fun a => 16 * I a ^ 4 * 2 ^ c a * (s a + (2 * r a + c a + 5) ^ 2), by ptime [PBound.pow],
    fun a => ⟨2 * r a + c a, ?_, fun S => ?_⟩⟩
  · have := pos a
    calc (B a + 1 : ℝ) ≤ 2 ^ c a / (2 * I a) ^ 2 := (le_div_iff₀ (by positivity)).2 (mod_cast (enough a).le)
      _ = _ := by field
  · calc _ ≤ I a * (16 * I a ^ 3 * 2 ^ (2 * r a + c a) * ((S + 1) * (s a + (2 * r a + c a + 5) ^ 2))) := by
          rw [add_assoc S, add_one_mul S]
          gcongr
          exact Nat.le_mul_of_pos_right S (by positivity)
      _ = _ := by rw [pow_add, pow_mul]; ring

variable [Bits F] [Faithful F]

omit [DecidableEq F] in
/-- Circuits of polynomial size apply a fixed mask to a generator matrix, and bring the result to echelon form. -/
theorem exists_masking_circuit (hn : PTime e n) : ∃ s, PBound e s ∧ ∀ a (g : Mask F (n a)) m,
    HasCirc (fun x' : Mat F (n a) => codeBits m (g • (ofGenerator x' : Code F (n a)))) (s a) := by
  let _ : Coded (Idx F) := .ofFinite _
  have matrices : PSpace e fun a => Mat F (n a) := pspace_matrix (.fin hn) (.fin hn) (.const F)
  have masks : PTime (ext (ext e fun a => Mask F (n a)) fun p => Mat F (n p.1))
      fun p => p.1.2 • (ofGenerator p.2 : Code F (n p.1.1)) :=
    Mask.ptime_smul_code (F := fun _ => F) (.const F) (PTime.var (e := e) (ι := fun a => Mask F (n a))).weaken
      (ptime_ofGenerator (F := fun _ => F) (.const F) .var)
  obtain ⟨s₀, hs₀, action⟩ := PTime.hasCirc_codeBits (e := ext e fun a => Mask F (n a)) (W := fun p => Mat F (n p.1))
    (Y := fun p => Code F (n p.1)) (f := fun p x' => p.2 • (ofGenerator x' : Code F (n p.1))) masks (matrices.pull _ ptree_ext)
  obtain ⟨s, hs, le⟩ := hs₀.exists_forall_le (Mask.bounded (.const F) hn)
  exact ⟨s, hs, fun a g m => (action ⟨a, g⟩ m).mono (le ⟨a, g⟩)⟩

/-- The table of local symmetries that no circuit of size `S` refutes with a gap above `2^(-r)`. -/
theorem exists_table_circuit (hn : PTime e n) (maps : Listed e fun a => FewPairs (Point F (n a)) (k a)) (hr : PBound e r) :
    ∃ s, PBound e s ∧ ∀ a (x : Code F (n a)) (S : ℕ), ∃ L : LocalMaps (Point F (n a)),
      (∀ g : Mask F (n a), g • x = x → L.Contains (toPerm g)) ∧ L.Unrefuted (Mask F (n a)) x (k a) S (1 / 2 ^ r a) ∧
      ∃ T : Mat F (n a) → FewPairs (Point F (n a)) (k a) → F2, HasCirc T ((S + 1) * 4 ^ r a * s a) ∧
        ∀ x' (h : Mask F (n a)), ofGenerator x' = h • x → ({R | T x' R = 1} : Finset _) = L.table (k a) (toPerm h) := by
  obtain ⟨s, hs, action⟩ := exists_masking_circuit F hn
  have pairs : Listed e fun a => Point F (n a) × Point F (n a) := by ptime
  obtain ⟨t, ht, samples⟩ := exists_sample_count ((PBound.const 2).mul (PTime.fintypeCard maps).pbound)
    (PTime.fintypeCard pairs).pbound hs hr fun _ => by positivity
  refine ⟨t, ht, fun a x S => ?_⟩
  obtain ⟨b, enough, total⟩ := samples a
  obtain ⟨L, contains, unrefuted, entries⟩ := exists_colors (Ω := Point F (n a)) (k := k a) (γ := 1 / 2 ^ r a)
    ⟨action a, le_rfl, card_mask_le_two_pow F (n a), by positivity, enough⟩ x S
  choose C hC right using entries
  exact ⟨L, contains, unrefuted, fun x' R => C R x',
    (HasCirc.pi_const hC).mono ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ two_pos)).trans (total S)),
    fun x' h eq => Finset.ext fun R => (mem_filter_univ R).trans (right R x' h eq)⟩

/-- The rest of the solver, with its advice built in. -/
theorem exists_solver_circuit (hn : PTime e n) (hk : PTime e k) (maps : Listed e fun a => FewPairs (Point F (n a)) (k a))
    (hM : PBound e M) (hQ : PBound e Q) :
    ∃ s, PBound e s ∧ ∀ a (x : Code F (n a)) plan (scripts : List (List (MarkingMove (Point F (n a))))),
      Plan.Short (M a) plan → scripts.length ≤ Q a → (∀ script ∈ scripts, script.length ≤ Q a) →
      HasCirc (fun p : Mat F (n a) × (FewPairs (Point F (n a)) (k a) → F2) =>
        (trySorting x plan scripts (ofGenerator p.1) ({R | p.2 R = 1} : Finset _)).toMatrix) (s a) := by
  let _ : Coded (Idx F) := .ofFinite _
  have hF : PRing e fun _ => F := .const F
  have matrices : PSpace e fun a => Mat F (n a) := pspace_matrix (.fin hn) (.fin hn) (.const F)
  obtain ⟨s₀, hs₀, circuit⟩ :=
    PTime.hasCirc (e := ext e fun a => Code F (n a) × Plan F (n a) × List (List (MarkingMove (Point F (n a)))))
      (X := fun z => Mat F (n z.1) × (FewPairs (Point F (n z.1)) (k z.1) → F2)) (Y := fun z => Mat F (n z.1))
      (f := fun z p => (trySorting z.2.1 z.2.2.1 z.2.2.2 (ofGenerator p.1) ({R | p.2 R = 1} : Finset _)).toMatrix) (by ptime)
      ((matrices.prod (.arrow maps (.const F2))).pull _ ptree_ext) (matrices.pull _ ptree_ext)
  -- The advice has polynomial length.
  have moves : Bounded e fun a => MarkingMove (Point F (n a)) := by ptime
  obtain ⟨bits, hbits, advice⟩ := (SmallIf.of_bounded (P := fun _ _ => True) (bounded_subspace hF (.fin hn))).prod
    ((Plan.smallIf hF hn hM).prod (.list hQ (.length_le hQ moves)))
  obtain ⟨s, hs, le⟩ := PBound.uniform (m := fun a z => s₀ ⟨a, z⟩) hs₀ hbits
  exact ⟨s, hs, fun a x plan scripts hplan few short =>
    (circuit ⟨a, x, plan, scripts⟩).mono (le a _ (advice a _ ⟨trivial, hplan, few, short⟩))⟩

end AnyHardCode
