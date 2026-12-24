import ThreeXors.KinderWorld.Hybrids
import ThreeXors.Paper.StatementsInFull
import Shared.Complexity.Bits.Renaming
import Shared.Cryptography.Efficient
import Shared.Cryptography.Pseudorandom.Generators
import Shared.Probability.Duality.Weights
import Shared.Probability.Part

/-! # From the worst case to the labels of Section 2

The main proof uses the hint problem in the worst case, with labels as long as the string of hidden bits (Definition 12.42).
Section 2 asks for a distribution of instances, and for labels of any polynomial length. The minimax theorem gives the
distribution, and a pseudorandom generator lengthens the labels, as in Lemma 16.5. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography Shared Paper

/-! ## A circuit that runs descriptions -/

theorem hasCirc_foldl {α : Type} [Bits α] {c : ℕ} : ∀ {n : ℕ} {f : Fin n → α × F2 → F2}, (∀ j, HasCirc (f j) c) →
    HasCirc (fun x => Fin.foldl n (fun v j => f j (x, v)) 0) (n * c)
  | 0, _, _ => (IsProj.const (0 : F2)).hasCirc.congr fun _ => Fin.foldl_zero ..
  | n + 1, f, h =>
    (((hasCirc_foldl (f := fun j => f j.castSucc) fun _ => h _).share (h (.last n))).congr fun _ =>
      Fin.foldl_succ_last ..).mono (Nat.succ_mul n c).ge

theorem hasCirc_run (l s m : ℕ) :
    HasCirc (fun p : Description l s m × Str l => p.1.run p.2) ((l + s + m) * ((l + s + m) * 16)) := by
  let X := (Description l s m × Str l) × Str (l + s + m)
  have gate (i j : Fin (l + s + m)) : HasCirc (fun r : X × F2 => r.1.1.1 i j r.2 (r.1.2 j)) 16 := by
    have table : HasCirc (fun r : X × F2 => r.1.1.1 i j) 0 := IsProj.hasCirc (by unfold X; fun_prop)
    have value : HasCirc (fun r : X × F2 => r.2) 0 := IsProj.hasCirc (by fun_prop)
    have wire : HasCirc (fun r : X × F2 => r.1.2 j) 0 := IsProj.hasCirc (by unfold X; fun_prop)
    exact ((table.lookup value).lookup wire).mono (by simp)
  let step (i : Fin (l + s + m)) (q : X) : F2 :=
    if h : i.val < l then q.1.2 ⟨i, h⟩
    else Fin.foldl i (fun v j => q.1.1 i (j.castLE i.2.le) v (q.2 (j.castLE i.2.le))) 0
  have each (i) : HasCirc (step i) ((l + s + m) * 16) := by
    by_cases h : i.val < l
    · exact (IsProj.hasCirc (f := fun q : X => q.1.2 ⟨i, h⟩) (by unfold X; fun_prop)).congr fun _ => dite_eq_left h
    · exact ((hasCirc_foldl fun j : Fin i => gate i (j.castLE i.2.le)).congr fun _ => dite_eq_right h).mono
        (Nat.mul_le_mul_right _ i.2.le)
  have wires := HasCirc.rank (·.val) (v := fun (p : Description l s m × Str l) i => p.1.wire p.2 i) (step := step) each
    (fun i x w w' same => dite_congr rfl (fun _ => rfl) fun _ =>
      congrArg (Fin.foldl i · (0 : F2)) (funext₂ fun v j => congrArg _ (same _ j.2)))
    fun x i => Description.wire.eq_1 ..
  rw [Fintype.card_fin] at wires
  exact (IsProj.pi (f := fun (w : Str (l + s + m)) (o : Fin m) => w (o.natAdd (l + s))) fun _ => .apply _).comp_circ wires

/-! ## A hard distribution of instances -/

section OneLength
variable {N s h k S T B : ℕ} [NeZero N] {ε δ : ℝ}

/-- The probability that C finds the first hidden bit of the instance p. -/
def success (p : Description N s (N * N) × Str N) (C : Description N s (N * N) × (Fin N → F2 → Str N) → F2) : ℝ :=
  (law (hintInstance p.1 p.2)).pr (C · = p.2 0)

/-- The hint problem is hard for instances drawn from μ. -/
def HardOnAverage (μ : Law (Description N s (N * N) × Str N)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C, HasCirc C S → μ.ex (success · C) ≤ 1 / 2 + ε

/-- If every distribution of instances had a good circuit, then a list of such circuits would be good on every instance. -/
theorem exists_hardOnAverage (pos : 0 < S) (hard : ∀ A, circuits.Computes A S →
    ∃ (g : Description N s (N * N)) (x : Str N), ((law (hintInstance g x)).bind A).pr (· = x 0) < 1 / 2 + 1 / S) :
    ∃ μ : Law (Description N s (N * N) × Str N), HardOnAverage μ S (2 * (1 / S)) := by
  classical
  by_contra easy
  have reply (μ : Law (Description N s (N * N) × Str N)) :
      ∃ C, HasCirc C S ∧ 1 / 2 + 2 * (1 / S : ℝ) ≤ μ.ex (success · C) := by
    by_contra! none
    exact easy ⟨μ, fun C hC => (none C hC).le⟩
  have small : (0 : ℝ) < 1 / S := one_div_pos.2 (Nat.cast_pos.2 pos)
  obtain ⟨r, long⟩ := exists_nat_ge (Real.log (Fintype.card (Description N s (N * N) × Str N)) / (2 * (1 / S : ℝ) ^ 2))
  rw [div_le_iff₀ (by positivity)] at long
  obtain ⟨C, size, good⟩ := minimax_sparse (a := 0) (b := 1) (N := r + 1) (HasCirc · S) success one_pos
    (fun _ _ _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩) reply small (by push_cast; nlinarith [sq_nonneg (1 / S : ℝ)])
  obtain ⟨g, x, fails⟩ := hard (fun y => law (C · y)) ⟨r, C, size, fun _ => rfl⟩
  have mean : ((law (hintInstance g x)).bind fun y => law (C · y)).pr (· = x 0) =
      (unif (Fin (r + 1))).ex fun t => success (g, x) (C t) := Law.ex_comm ..
  have total := good (g, x)
  rw [mean, ex_unif, Fintype.card_fin, div_lt_iff₀ (by positivity)] at fails
  linarith

/-! ## More hidden bits, and longer labels -/

/-- The further hidden bits are 0. -/
def extend (h : ℕ) (x : Str N) : Str (h + 1) := fun v => if lt : v.val < N then x ⟨v, lt⟩ else 0

/-- The string y holds a label for each of the first N hidden bits. The other bits select the label 0. -/
def shortLabels (h : ℕ) (y : Str (N * N)) (v : Fin (h + 1)) : Str N :=
  if lt : v.val < N then fun j => y (finProdFinEquiv (⟨v, lt⟩, j)) else 0

theorem exists_longer_labels (le : N ≤ h + 1) {μ : Law (Description N s (N * N) × Str N)} {G : Str N → Str k}
    (circ : HasCirc G T) (size : 16 * (N + s + N * N) ^ 2 + (h + 1) * T ≤ B)
    (hard : HardOnAverage μ (S + (h + 1) * (2 * T)) ε) (secure : Pseudorandom (law G) S δ) :
    ∃ H : HintProblem h k, H.HasSize B ∧ Unpredictable H.game S (1 / 2 + (ε + (h + 1) * δ)) := by
  classical
  obtain ⟨code, names⟩ := exists_isRenaming (Description N s (N * N))
  refine ⟨⟨_, μ.map fun p => (code p.1, extend h p.2),
    fun w c v => G (shortLabels h ((code.symm w).run fun i => c (i.castLE le)) v)⟩, ⟨?_, ?_⟩, fun A hA => ?_⟩
  · simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card]
    nlinarith [Nat.zero_le ((h + 1) * T)]
  · have stretch : HasCirc (fun (y : Str (N * N)) v => G (shortLabels h y v)) _ := .pi_const fun v =>
      circ.comp_proj (by unfold shortLabels; split_ifs <;> fun_prop)
    have run := (hasCirc_run N s (N * N)).comp_proj
      (f := fun q : Str _ × Str (h + 1) => (code.symm q.1, fun i : Fin N => q.2 (i.castLE le)))
      ((names.proj_symm.comp IsProj.id.fst).prodMk (by fun_prop))
    refine (stretch.comp run).mono ?_
    rw [Fintype.card_fin]
    nlinarith
  -- The reduction adds the further bits, with the seeds Z for the labels that they do not select, and lengthens all labels.
  let C (Z : Fin (h + 1) → Str N) (y : Description N s (N * N) × (Fin N → F2 → Str N)) : F2 :=
    A (code y.1, fun v β => G (if lt : v.val < N then y.2 ⟨v, lt⟩ β else if β = 0 then 0 else Z v))
  have cheap (Z) : HasCirc (C Z) (S + (h + 1) * (2 * T)) := by
    refine (hA.comp (((names.proj.comp IsProj.id.fst).hasCirc (s := 0)).prodMk
      (.pi_const fun v => .pi_const fun β => circ.comp_proj ?_))).mono (by simp)
    split_ifs <;> fun_prop
  have each (g : Description N s (N * N)) (x : Str N) :
      ((unif (Fin (h + 1) → Str k)).pr fun other =>
        A (code g, select (extend h x) (fun v => G (shortLabels h (g.run x) v)) other) = x 0) ≤
      ((unif (Fin (h + 1) → Str N)).ex fun Z => success (g, x) (C Z)) + (h + 1) * δ := by
    let test (other : Fin (h + 1) → Str k) : F2 :=
      A (code g, select (extend h x) (fun v => G (shortLabels h (g.run x) v)) other)
    have replaced := (Indist.iid secure (Fin (h + 1))).accept (D := test)
      (hA.comp_proj (.prodMk (.const _) (.pi fun v => .pi fun β => .ite _ (.const _) (.apply v)))) (x 0)
    rw [← unif_fun, Law.iid, ← law_pi_eq_pi, Fintype.card_fin, pr_law] at replaced
    -- The seeds of the labels that are not selected come from the instance and from Z.
    let place (v : Fin (h + 1)) : Fin (h + 1) ⊕ Fin N × F2 :=
      if lt : v.val < N then .inr (⟨v, lt⟩, x ⟨v, lt⟩ + 1) else .inl v
    have distinct : place.Injective := by
      intro v v' same
      simp only [place] at same
      split_ifs at same
      · exact Fin.ext (Fin.mk.inj (Prod.mk.inj (Sum.inr.inj same)).1)
      · exact Sum.inl.inj same
    let join (q : (Fin (h + 1) → Str N) × (Fin N → F2 → Str N)) : Fin (h + 1) ⊕ Fin N × F2 → Str N :=
      Sum.elim q.1 fun i => q.2 i.1 i.2
    have whole : join.Bijective := Function.bijective_iff_has_inverse.2
      ⟨fun f => (fun v => f (.inl v), fun i β => f (.inr (i, β))), fun _ => rfl, fun f => funext (by rintro (_ | _) <;> rfl)⟩
    have seeds : (law fun q v => join q (place v)) = unif (Fin (h + 1) → Str N) :=
      (law_comp (law_bijective whole) fun f v => f (place v)).trans (law_restrict distinct)
    have same : ((unif (Fin (h + 1) → Str N)).pr fun z => test (fun v => G (z v)) = x 0) =
        (unif (Fin (h + 1) → Str N)).ex fun Z => success (g, x) (C Z) := by
      rw [← pr_unif_comp seeds, Law.pr, ex_unif_pair]
      refine Law.ex_congr _ fun Z => Law.pr_congr (unif (Fin N → F2 → Str N)) fun z => iff_of_eq (congrArg (· = x 0) ?_)
      refine congrArg (fun labels => A (code g, labels)) (funext₂ fun v β => ?_)
      have flip : ∀ b c : F2, b ≠ c → c + 1 = b := by decide
      by_cases lt : v.val < N
      · by_cases selected : β = x ⟨v, lt⟩
        · simp [select, extend, shortLabels, hintInstance, lt, selected]
        · simp [select, extend, hintInstance, join, place, lt, selected, flip _ _ selected]
      · by_cases selected : β = 0 <;> simp [select, extend, shortLabels, join, place, lt, selected]
    rw [same] at replaced
    push_cast at replaced
    linarith [(abs_le.1 replaced).1]
  have first (x : Str N) : extend h x 0 = x 0 := (dite_eq_left (NeZero.pos N)).trans (congrArg x (Fin.ext (by simp)))
  have kept (x : Str N) : (fun i : Fin N => extend h x (i.castLE le)) = x := funext fun i => dite_eq_left i.2
  calc _ = μ.ex fun p => (unif (Fin (h + 1) → Str k)).pr fun other =>
        A (code p.1, select (extend h p.2) (fun v => G (shortLabels h (p.1.run p.2) v)) other) = p.2 0 := by
        simp only [HintProblem.game, Law.bind_eq, Law.pure_eq, Law.map_bind, Law.pr_bind, Equiv.symm_apply_apply, first, kept]
        rfl
    _ ≤ μ.ex fun p => ((unif (Fin (h + 1) → Str N)).ex fun Z => success p (C Z)) + (h + 1) * δ :=
        μ.ex_mono fun p => each p.1 p.2
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, Law.ex_comm, ← add_assoc]
        exact add_le_add ((unif _).ex_le_const fun Z => hard _ (cheap Z)) le_rfl

end OneLength

/-! ## All lengths -/

/-- One sequence of objects serves against every polynomial size: at each n, take an object for the largest exponent up to n. -/
theorem exists_for_all_sizes {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → ℕ → ℝ → Prop}
    (mono : ∀ n a S S' ε ε', P n a S ε → S' ≤ S → ε ≤ ε' → P n a S' ε')
    (h : Polynomially fun n S ε => ∃ a, P n a S ε) : ∃ a : ∀ n, α n, Polynomially fun n => P n (a n) := by
  classical
  let Q (n c : ℕ) : Prop := ∃ a, P n a (n ^ c) (1 / (n ^ c : ℕ))
  have pick (n) : ∃ a, ∀ c ≤ n, Q n c → 0 < n → P n a (n ^ c) (1 / (n ^ c : ℕ)) := by
    by_cases some : Q n (Nat.findGreatest (Q n) n)
    · obtain ⟨a, best⟩ := some
      refine ⟨a, fun c le holds pos => ?_⟩
      have smaller := Nat.pow_le_pow_right pos (Nat.le_findGreatest le holds)
      exact mono _ _ _ _ _ _ best smaller (one_div_natCast_le (Nat.pow_pos pos) smaller)
    · exact ⟨Classical.arbitrary _, fun c le holds _ => absurd (Nat.findGreatest_spec le holds) some⟩
  choose a serves using pick
  refine ⟨a, fun c => ?_⟩
  filter_upwards [h c, eventually_ge_atTop c, eventually_gt_atTop 0] with n holds le pos using serves n c le holds pos

theorem labels_of_worst_case (hard : circuits.HintProblemIsHard Polynomially) (prg : GeneratorExists Polynomially) :
    HardHintProblemsExist := by
  refine ⟨1, fun a => ?_⟩
  obtain ⟨G, fast, secure⟩ := prg.stretch (m := fun N => (2 * N) ^ a) (polyTime_iff_ptime.2 (by ptime))
  obtain ⟨T, ⟨c, bound⟩, circ⟩ := fast.polySize
  let average (N S : ℕ) (ε : ℝ) : Prop := ∀ u, N = 2 ^ u →
    ∃ μ : Law (Description (2 ^ u) ((2 ^ u) ^ 3) (2 ^ u * 2 ^ u) × Str (2 ^ u)), HardOnAverage μ S (2 * ε)
  have weaker : Monotonic average := fun _ _ _ _ _ h hS hε u e =>
    (h u e).imp fun _ h C hC => (h C (hC.mono hS)).trans (by linarith)
  have drawn : Polynomially average := fun c => by
    filter_upwards [hard c, eventually_gt_atTop 0] with N hard pos u e
    exact exists_hardOnAverage (Nat.pow_pos pos) (hard u e)
  -- At the security parameter n, take the largest power of two N up to n.
  let N (n : ℕ) := 2 ^ Nat.log 2 n
  have above (n) : n ≤ 2 * N n := (Nat.lt_pow_succ_log_self one_lt_two n).le.trans_eq (pow_succ' 2 _)
  have large : ∀ᶠ n in atTop, n ≤ N n ^ 2 := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    nlinarith [above n]
  let cost (n : ℕ) := n ^ c + c
  obtain ⟨b, size⟩ := polyBounded_iff_eventually.1 (show PolyBounded fun n =>
    16 * (n + n ^ 3 + n * n) ^ 2 + (n ^ 1 + 1) * cost n by unfold cost; fun_prop)
  have generator : Monotonic fun N => Pseudorandom (law (G N)) := fun _ _ _ _ _ => Pseudorandom.mono
  have some_problem (n : ℕ) : Nonempty (HintProblem (n ^ 1) (n ^ a)) := ⟨⟨0, .pure 0, 0⟩⟩
  have unpredictable (n) (H : HintProblem (n ^ 1) (n ^ a)) (S S' : ℕ) (ε ε' : ℝ)
      (h : H.HasSize (n ^ b) ∧ Unpredictable H.game S (1 / 2 + ε)) (hS : S' ≤ S) (hε : ε ≤ ε') :
      H.HasSize (n ^ b) ∧ Unpredictable H.game S' (1 / 2 + ε') := ⟨h.1, h.2.mono hS (by linarith)⟩
  suffices each : Polynomially fun n S ε => ∃ H : HintProblem (n ^ 1) (n ^ a),
      H.HasSize (n ^ b) ∧ Unpredictable H.game S (1 / 2 + ε) by
    obtain ⟨H, works⟩ := exists_for_all_sizes unpredictable each
    exact ⟨H, b, (works 0).mono fun _ h => h.1, works.imp (.of_forall fun _ _ _ h => h.2)⟩
  refine ((Level.comp drawn weaker large).and (Level.comp secure generator large)).of_reduces
    (.linear (a := fun _ => 1) (t := fun n => (n ^ 1 + 1) * (2 * cost n)) (m := fun n => n ^ 1 + 3)
      ((weaker.comp N).and (generator.comp N)) (fun n _ _ _ _ h hS hε => h.imp fun H h => unpredictable n H _ _ _ _ h hS hε)
      (.const 1) (by unfold cost; fun_prop) (by fun_prop) ?_)
  filter_upwards [size, eventually_ne_atTop 0] with n size pos S ε _ ⟨drawn, secure⟩
  rw [one_mul] at drawn secure
  obtain ⟨μ, hard⟩ := drawn _ rfl
  have below : N n ≤ n := Nat.pow_log_le_self 2 pos
  have shorter := Nat.pow_le_pow_left (above n) a
  have cut : IsProj fun (y : Str ((2 * N n) ^ a)) (j : Fin (n ^ a)) => y (j.castLE shorter) := by fun_prop
  obtain ⟨H, small, safe⟩ := exists_longer_labels (h := n ^ 1) (B := n ^ b) (T := cost n) (S := S) (δ := ε)
    (G := fun z j => G (N n) z (j.castLE shorter)) (by rw [pow_one]; omega)
    (cut.comp_circ ((circ _).mono ((bound _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left below c) c))))
    (le_trans (by gcongr) size) hard
    (pseudorandom_rearrange (μ := law (G (N n))) (secure.mono (Nat.le_add_right ..) le_rfl) cut (law_restrict (Fin.castLE_injective shorter)))
  exact ⟨H, small, safe.mono le_rfl (le_of_eq (by push_cast; ring))⟩

end ThreeXors.KinderWorld
