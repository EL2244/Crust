import Vrf.Select.Proof.TieTop
import Vrf.Qrom.Proof.Counted.Closed
/-! # Witnesses, broken variants and pins for the selection lemma -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G Y α : Type} {V : Z → Type} {RG : G → Type}

/-! ## Pins -/
theorem given_left (g : Table V) (z : Z) (k : V z → Prog (Z ⊕ G) (Two V RG) α) : given g (.ask (.inl z) k) = given g (k (g z)) := rfl
theorem given_right (g : Table V) (x : G) (k : RG x → Prog (Z ⊕ G) (Two V RG) α) :
    given g (.ask (.inr x) k) = .ask x fun r => given g (k r) := rfl
/-- A test that passes on all outputs passes with chance 1. -/
theorem passes_all (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) : passes ν E p (fun _ => True) = 1 := by
  rw [passes, ← mean_ind_true, law_map, Common.mean_map]; simp
/-- One call passes with the share of the good answers. -/
theorem passes_one (ν : (z : Z) → PMF (V z)) (E : Env G RG) (z : Z) (T : V z → Prop) :
    passes ν E (call (R := Two V RG) (.inl z)) T = mean (ν z) fun v => ind (T v) := by
  rw [passes, ← mean_ind_true, law_map, Common.mean_map]
  simp [Env.law, Core.beside, Env.random, call, lawWith, PMF.map_bind, PMF.pure_map]
theorem implies_pure {ν : (z : Z) → PMF (V z)} {p : Prog (Z ⊕ Empty) (Two V fun _ => Unit) α} {test : α → Prop} {win}
    (out : Table V → α) (e : ∀ g, given g p = pure (out g)) (h : ∀ g, test (out g) → win g (out g)) :
    Implies ν Env.closed p test win := fun g _ y hy t => by
  have : Env.closed.law (pure (out g)) = .pure (out g) := by
    simp [Env.law, Env.closed, Env.fixed, pure, lawWith, PMF.pure_map]
  rw [e, this, PMF.mem_support_pure_iff] at hy
  exact hy ▸ h g (hy ▸ t)
theorem player {a : G → Bool} {o : Z → Bool} {p : Prog (Z ⊕ G) (Two V RG) α} {h}
    (c : Law.Calls (Sum.elim o fun _ => false) p h) : Player a o 0 0 h p :=
  (Counted.classical c).mono (Nat.zero_le _) le_rfl le_rfl le_rfl
theorem tabled_closed (a) : Tabled Env.closed a := Lifting.tabled_fixed ..
theorem work_classical (c : ℝ) (hc : 0 ≤ c) : Core.work (0 : ℕ) (0 : ℕ) c = c := by simp [Core.work, Real.sq_sqrt hc]

/-! ## The premises hold together -/
/-- Each place reads the whole answer of one random function. -/
def plain (Z Y : Type) [Fintype Y] [Nonempty Y] (t : ℕ) : Places (fun _ : Z => Y) Y t := ⟨fun _ _ => True, fun _ _ y => y, fun _ => unif Y⟩
instance : Nonempty (Places V Y 0) := ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
instance : Nonempty (Kind Z) := ⟨.free⟩
instance : Nonempty (Skel Z α) := ⟨.node Empty .free Empty.elim⟩
variable [Fintype Y] [Nonempty Y]
theorem plain_ok (t : ℕ) : (plain Z Y t).Ok (fun _ => unif Y) all :=
  fun _ _ _ => ⟨rfl, fun y => by rw [show (plain Z Y t).read _ _ = id from rfl, PMF.map_id]; rfl⟩
theorem plain_density (t : ℕ) (S : Set (Fin t → Y)) : (plain Z Y t).density S = mean (unif _) fun y => ind (y ∈ S) := by
  rw [unif_pi]; exact tsum_congr fun y => by rw [each_apply]; rfl
/-- Tuples in the range of f have density |Y|^(1 - t) at most. -/
theorem range_density (t : ℕ) (f : Y → Fin (t + 1) → Y) :
    (plain Z Y (t + 1)).density (Set.range f) ≤ ((Fintype.card Y : ℝ≥0∞) ^ t)⁻¹ := by
  have n : (Fintype.card Y : ℝ≥0∞) ≠ 0 := by simp
  refine (plain_density ..).trans_le ((mean_unif_set _ (Fintype.card Y) ?_).trans_eq ?_)
  · rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ', ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl n) (.inl (by simp)), mul_right_comm, ENNReal.inv_mul_cancel n (by simp), one_mul]
/-- Three equal values of 256 bits at the work 2^128: the bound is 2^-128. -/
theorem triple : ENNReal.ofReal (((2 : ℝ) ^ 128) ^ 3) * (plain ℕ (Fin (2 ^ 256)) 3).density (Set.range fun y _ => y) ≤ (2 ^ 128)⁻¹ := by
  refine (mul_le_mul_right (range_density 2 _) _).trans_eq ?_
  rw [Fintype.card_fin, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, show 256 * 2 = 128 * 3 + 128 from rfl, pow_add,
    ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
/-- A player with no query meets the premises, and its chance is the bound. -/
theorem tight (T : Set Y) : let S : Set (Fin 1 → Y) := {y | y 0 ∈ T}
    let verify (_ : Unit) : Prog (Unit ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) Y := call (R := Two (fun _ => Y) fun _ => Unit) (.inl ())
    Player all all 0 0 0 (pure () : Prog (Unit ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) Unit) ∧
    Implies (fun _ => unif Y) Env.closed (checked (pure ()) verify) (·.2 ∈ T) (fun g _ => (plain Unit Y 1).Hit S g fun _ => ()) ∧
    passes (fun _ => unif Y) Env.closed (checked (pure ()) verify) (·.2 ∈ T) =
      .ofReal (Core.work (0 : ℕ) (0 : ℕ) ((0 : ℕ) + 1) ^ 1) * (plain Unit Y 1).density S := by
  intro S verify
  refine ⟨player trivial,
    implies_pure (fun g => ((), g ())) (fun _ => rfl) fun g t => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => trivial, t⟩, ?_⟩
  rw [work_classical _ (by simp), plain_density, ← mean_unif_congr (Equiv.funUnique (Fin 1) Y).symm]
  refine (passes_one (fun _ : Unit => unif Y) Env.closed () (· ∈ T)).trans ?_
  simp [S]

/-- The counts bind: a program that asks one point and picks its output by the answer is no player without queries. -/
theorem counts_bind (after : TuplesAfter) : ¬ Player all all 0 0 0
    (.ask (.inl true) .ret : Prog (Bool ⊕ Empty) (Two (fun _ => Bool) fun _ => Unit) Bool) := fun pl => by
  have := after _ _ _ _ _ _ _ (fun _ => unif Bool) Env.closed all all 1 (plain Bool Bool 1) (Set.range fun _ : Bool => fun _ => true) _
    (fun x => call (R := Two (fun _ => Bool) fun _ => Unit) (.inl x)) (·.2 = true) (fun x _ => x) 0 0 0 (plain_ok 1)
    (tabled_closed _) pl (implies_pure (fun g => (g true, g (g true))) (fun _ => rfl) fun g t =>
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => trivial, true, funext fun _ => t.symm⟩)
  rw [work_classical _ (by simp), plain_density, ← mean_unif_congr (Equiv.funUnique (Fin 1) Bool).symm, passes,
    ← mean_ind_true, law_map, Common.mean_map] at this
  simp [Env.law, Core.beside, Env.random, checked, call, lawWith, PMF.map_bind, PMF.pure_map, bind, Prog.bind, Functor.map,
    mean_unif, funext_iff, update] at this
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at this
  norm_num [ENNReal.toReal_add] at this

/-! ## Broken variants -/
/-- The selection lemma for another notion of a hit, where the set may follow the points. -/
def Variant (hit : {Z : Type} → {t : ℕ} → (Fin t → Z) → Prop) (follows : Prop) : Prop :=
  ∀ (Z Y : Type) [Fintype Y] [Nonempty Y] (t : ℕ) (S : (Fin t → Z) → Set (Fin t → Y)) (ε : ℝ≥0∞)
    (p : Prog (Z ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) (Fin t → Z)) test (q d h : ℕ), (follows ∨ ∀ z z', S z = S z') →
    (∀ z, (plain Z Y t).density (S z) ≤ ε) → Player all all q d h p →
    Implies (fun _ => unif Y) Env.closed p test (fun g z => hit z ∧ (fun i => g (z i)) ∈ S z) →
    passes (fun _ => unif Y) Env.closed p test ≤ .ofReal (Core.work q d (h + 1) ^ t) * ε
/-- The variant with distinct points and a fixed set is the lemma. -/
theorem variant_holds (after : TuplesAfter) : Variant Injective False := by
  intro Z Y _ _ t S ε p test q d h one dens pl imp
  obtain ⟨z₀, -⟩ := ((Core.beside (.random fun _ => unif Y) Env.closed).law p).support_nonempty
  have imp' : Implies (fun _ => unif Y) Env.closed p test fun g z => (plain Z Y t).Hit (S z₀) g z :=
    fun g f y hy u => ⟨(imp g f y hy u).1, fun _ => trivial, (one.resolve_left id) y z₀ ▸ (imp g f y hy u).2⟩
  exact (unchecked _ imp').1.trans_le ((after _ _ _ _ _ _ _ _ _ all all t _ _ _ _ _ id q d h (plain_ok t) (tabled_closed _) pl
    (unchecked _ imp').2).trans (mul_le_mul_right (dens z₀) _))
/-- One point, output twice, has two equal answers. -/
theorem not_repeated : ¬ Variant (fun _ => True) False := fun h => by
  have := h Unit Bool 2 (fun _ => Set.range fun y _ => y) _ (pure fun _ => ()) (fun _ => True) 0 0 0 (.inr fun _ _ => rfl)
    (fun _ => range_density 1 _) (player trivial)
    (implies_pure (fun _ _ => ()) (fun _ => rfl) fun g _ => ⟨trivial, g (), rfl⟩)
  rw [passes_all, work_classical _ (by simp)] at this
  norm_num at this
/-- The second point names the first answer. -/
theorem not_following : ¬ Variant Injective True := fun h => by
  have := h (Option (Fin 8)) (Fin 8) 2 (fun z => Set.range fun y => ![(z 1).getD 0, y]) _
    (.ask (.inl none) fun y => .ret ![none, some y]) (fun _ => True) 0 0 1 (.inl trivial) (fun _ => range_density 1 _)
    (player ⟨le_rfl, fun _ => trivial⟩)
    (implies_pure (fun g => ![none, some (g none)]) (fun _ => rfl) fun g _ =>
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, g (some (g none)), funext fun i => by fin_cases i <;> rfl⟩)
  rw [passes_all, work_classical _ (by positivity), ← ENNReal.toReal_le_toReal (by simp) (by finiteness)] at this
  norm_num at this
end Vrf.Select.Witness
