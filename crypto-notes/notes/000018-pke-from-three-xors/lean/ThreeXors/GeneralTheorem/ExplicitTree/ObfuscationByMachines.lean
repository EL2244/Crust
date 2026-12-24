import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionByMachines
import ThreeXors.GeneralTheorem.ExplicitTree.PolynomialAndSubexponentialHardness

/-! # Obfuscation by machines, on strings of one length

Common random strings, coins and obfuscated programs are padded to the length 2^(a n) (Lemma 29.2(c)), and obfuscation
and evaluation are each run by one machine. This is the form of Theorem 29.11(b). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

variable {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n m : ι → ℕ} {H : ι → ℕ → Prop} {k : ℕ}

/-- Obfuscators with a common random string, as two maps that each read one string of bits. -/
def setupOnStrings {l t B : ℕ} (O : V B → Obf l t B B) : Generic.Setup B l t :=
  ⟨fun z : V (B + (4 * (l + t + t) ^ 2 + B)) => (O (left z)).obf (left (right z), right (right z)),
    fun z : V (B + (B + l)) => (O (left z)).eval (left (right z), right (right z))⟩

/-- Fixing the common random string gives back the obfuscator for that string. -/
theorem setupOnStrings_fix {l t B : ℕ} (O : V B → Obf l t B B) (y : V B) :
    (setupOnStrings O).fix y = GateRows.ofObf (O y) := by
  have a : (fun z : V (4 * (l + t + t) ^ 2 + B) =>
      (O (left (Fin.append y z))).obf (left (right (Fin.append y z)), right (right (Fin.append y z)))) =
      fun z => (O y).obf (left z, right z) := by simp only [left_append, right_append]
  have b : (fun z : V (B + l) =>
      (O (left (Fin.append y z))).eval (left (right (Fin.append y z)), right (right (Fin.append y z)))) =
      fun z => (O y).eval (left z, right z) := by simp only [left_append, right_append]
  unfold Generic.Setup.fix GateRows.ofObf
  rw [ThreeXors.Bridge.append_fun, ← a, ← b]
  rfl

/-- A secure obfuscator stays secure when its arguments are joined into one string. -/
theorem ofObf_hides {l t r b S : ℕ} {ε : ℚ} {O : Obf l t r b} (h : O.Hides S ε) :
    Generic.Hides (GateRows.ofObf O) S ε := fun c c' e => by
  rw [ThreeXors.Bridge.append_fun]
  rw [CircuitObfuscation.run_eq, CircuitObfuscation.run_eq] at e
  refine (ind_iff (enum_bits _) (enum_bits _) _ _ _ _).2 ?_
  have key (c : V (4 * (l + t + t) ^ 2)) : (fun ρ : V r => O.obf (left (Fin.append c ρ), right (Fin.append c ρ))) =
      fun ρ => O.obf (c, ρ) := by
    simp only [left_append, right_append]
  have := h c c' e
  rw [← key c, ← key c'] at this
  exact this

/-- Padding an obfuscator changes neither its correctness nor its security (Lemma 29.2(c)). -/
theorem padObf_correct_and_secure {l s w r b B : ℕ} {O : V w → Obf l s r b} (le : w + r + b ≤ B) (y : V B) :
    ((O (resize B w y)).Errs 0 → (padObf B O y).Errs 0) ∧
      ∀ S ε, (O (resize B w y)).Hides S ε → (padObf B O y).Hides S ε := by
  refine ⟨fun good => errs_zero_of_always_correct fun c ρ x j => ?_, fun S ε good c c' same => ?_⟩
  · show (O (resize B w y)).eval (resize B b (resize b B _), x) j = _
    rw [resize_resize (by omega)]
    exact good.eq c _ x j
  · have key (c) : (law fun ρ => (padObf B O y).obf (c, ρ)) =
        (law fun ρ => (O (resize B w y)).obf (c, ρ)).map (resize b B) :=
      law_comp (law_resize (show r ≤ B by omega)) fun ρ => resize b B ((O (resize B w y)).obf (c, ρ))
    rw [key, key]
    exact (good c c' same).map_proj isProj_resize

/-- The two maps on strings are computable in polynomial time. -/
theorem ptime_setupOnStrings {α : Type} {e : α → Unif.Tree} {l t B : α → ℕ}
    {O : ∀ a, V (B a) → Obf (l a) (t a) (B a) (B a)} (h : UPub e O) :
    (PTime (ext e fun a => V (B a + (4 * (l a + t a + t a) ^ 2 + B a))) fun p =>
      (O p.1 (left p.2)).obf (left (right p.2), right (right p.2))) ∧
    PTime (ext e fun a => V (B a + (B a + l a))) fun p =>
      (O p.1 (left p.2)).eval (left (right p.2), right (right p.2)) := by
  have hP := h.pub
  have hk : PTime e fun a => 4 * (l a + t a + t a) ^ 2 :=
    (PTime.const 4).mulNat (((h.inputs.addNat h.gates).addNat h.gates).powConst 2)
  constructor
  · have rest : PTime (ext e fun a => V (B a + (4 * (l a + t a + t a) ^ 2 + B a))) fun p => right p.2 :=
      .right hP.weaken (hk.addNat hP).weaken .var
    exact h.obf.substAlong (f := fun a (q : V (B a) × V (4 * (l a + t a + t a) ^ 2) × V (B a)) => (O a q.1).obf q.2)
      _ ptree_ext
      ((PTime.left hP.weaken .var).pair ((PTime.left hk.weaken rest).pair (.right hk.weaken hP.weaken rest)))
  · have rest : PTime (ext e fun a => V (B a + (B a + l a))) fun p => right p.2 :=
      .right hP.weaken (hP.addNat h.inputs).weaken .var
    exact h.eval.substAlong (f := fun a (q : V (B a) × V (B a) × V (l a)) => (O a q.1).eval q.2) _ ptree_ext
      ((PTime.left hP.weaken .var).pair ((PTime.left hP.weaken rest).pair (.right hP.weaken h.inputs.weaken rest)))

/-- For every large a, the padded obfuscators run on machines, and are correct and secure for the same fraction of the
strings. Padding costs nothing here, and the level is stated with a loss only to match encryption. -/
theorem obfuscates (small : ∀ i, Ok i → 0 < n i ∧ m i ≤ n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    (h : ObfI (inp Ok args n) (fun i => m i.1) fun i => H i.1) (b : ℕ) :
    ∃ c, ∀ a ≥ c, Generic.Obfuscates Ok args a n m fun i β => H i (β + (a + b) * n i) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨w, r, s, O, time, good⟩ := h
  -- Add l and t to the numbers of an index.
  let Ok' (q : ι × ℕ × ℕ) : Prop := Ok q.1 ∧ q.2.1 ≤ 2 ^ m q.1 ∧ q.2.2 ≤ 2 ^ m q.1
  let args' (q : ι × ℕ × ℕ) : List ℕ := args q.1 ++ [q.2.1, q.2.2]
  have lt (q) (ok : Ok' q) : q.2.1 ≤ 2 ^ n q.1 ∧ q.2.2 ≤ 2 ^ n q.1 :=
    ⟨ok.2.1.trans (pow (small _ ok.1).2.1), ok.2.2.trans (pow (small _ ok.1).2.1)⟩
  have small' (q) (ok : Ok' q) : 0 < n q.1 ∧ (args' q).length = k + 2 ∧ ∀ x ∈ args' q, x ≤ 2 ^ n q.1 := by
    refine ⟨(small _ ok.1).1, by simp [args', (small _ ok.1).2.2.1], fun x hx => ?_⟩
    simp only [args', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    exacts [(small _ ok.1).2.2.2 x hx, (lt q ok).1, (lt q ok).2]
  -- The code that the family reads is computable from the new one.
  let φ (q : {q // Ok' q}) : {i // Ok i} × ℕ × ℕ := (⟨q.1.1, q.2.1⟩, q.1.2)
  have all : PTime (inp Ok' args' fun q => n q.1) fun q => args' q.1 := PTree.self.fst
  have two : PTime (inp Ok' args' fun q => n q.1) fun q => 2 ^ n q.1.1 := PTree.self.snd
  have first : PTime (inp Ok' args' fun q => n q.1) fun q => args q.1.1 := ((PTime.const k).take all).congr fun q => by
    rw [← (small _ q.2.1).2.2.1]; exact List.take_left.symm
  have last : PTime (inp Ok' args' fun q => n q.1) fun q => [q.1.2.1, q.1.2.2] :=
      ((PTime.const k).drop all).congr fun q => by
    rw [← (small _ q.2.1).2.2.1]; exact List.drop_left.symm
  have tree : PTree (inp Ok' args' fun q => n q.1)
      fun q => Unif.Tree.node (inp Ok args n (φ q).1) (Coded.enc (φ q).2) :=
    PTree.node (first.pair two) (PTree.node (PTree.fst last) (PTree.fst (PTree.snd last)))
  replace time := time.pull φ tree
  -- Pad all lengths to 2^(a n).
  obtain ⟨a₁, le⟩ := exists_le_two_pow_of_pbound small' ((time.pub.addNat time.coins).addNat time.text).pbound
  refine ⟨a₁ + 8, fun a ha => ?_⟩
  have time' := time.pad (two.two_pow_mul a)
  obtain ⟨F, eq⟩ := exists_extension_to_all_indices (Ok := Ok')
    (β := fun q => V (2 ^ (a * n q.1)) → Obf q.2.1 q.2.2 (2 ^ (a * n q.1)) (2 ^ (a * n q.1)))
    (fun _ _ => ⟨0, 0⟩) fun q => padObf (2 ^ (a * n q.1.1)) (O (φ q))
  replace time' : UPub (inp Ok' args' fun q => n q.1) fun q => F q.1 := eq ▸ time'
  -- A circuit and an input are shorter than that, so the length of an argument determines n.
  have four (q : ι × ℕ × ℕ) := four_le (a := a) (n := n q.1) (by omega)
  have fits (q) (ok : Ok' q) : 4 * (q.2.1 + q.2.2 + q.2.2) ^ 2 < 2 ^ (a * n q.1) ∧ q.2.1 < 2 ^ (a * n q.1) := by
    obtain ⟨x, y⟩ := lt q ok
    have np := (small' q ok).1
    have p1 := pow_le_pow_mul (show q.2.1 + q.2.2 + q.2.2 ≤ 2 ^ (n q.1 + 2) by rw [pow_add]; omega) 2
    have p2 := pow
      (show (n q.1 + 2) * 2 + 2 ≤ a * n q.1 from le_trans (by omega) (Nat.mul_le_mul_right _ (show 8 ≤ a by omega)))
    have p3 := Nat.pow_lt_pow_left (show q.2.1 + q.2.2 + q.2.2 < 2 ^ (n q.1 + 2) by
      have := Nat.two_pow_pos (n q.1); rw [pow_add]; omega) two_ne_zero
    have p4 := Nat.pow_lt_pow_right one_lt_two (show n q.1 < (n q.1 + 2) * 2 by omega)
    rw [← pow_mul] at p3
    rw [pow_add] at p2
    omega
  refine ⟨fun q => setupOnStrings (F q),
    runs_of_ptime (Ok := Ok') (args := args') (a₀ := a) (by omega) small' (fun q ok => ?_) time'.pub
      (ptime_setupOnStrings time').1,
    runs_of_ptime (Ok := Ok') (args := args') (a₀ := a) (by omega) small' (fun q ok => ?_) time'.gates
      (ptime_setupOnStrings time').2,
    fun q ok => ?_⟩
  · have := four q; have := fits q ok; omega
  · have := four q; have := fits q ok; omega
  -- A padded string is good if its prefix is, and that prefix is uniform.
  have long := le a (by omega) ⟨q, ok⟩
  have few := good (φ ⟨q, ok⟩) ok.2.1 ok.2.2
  rw [← law_resize (show w (φ ⟨q, ok⟩) ≤ 2 ^ (a * n q.1) from
    le_trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) long), pr_law] at few
  refine plain_le (n := 2 ^ (a * n q.1)) (le_trans (Law.pr_mono _ fun y => mt fun fine => ?_) few)
  rw [setupOnStrings_fix, show F q = _ from congrFun eq ⟨q, ok⟩]
  refine ⟨GateRows.ofObf_keeps ((padObf_correct_and_secure long y).1 fine.1),
    fun β hyp => ofObf_hides ((padObf_correct_and_secure long y).2 _ _
      (hides_le (fine.2 _ hyp) (pow (Nat.le_add_right ..)) ?_))⟩
  rw [Rat.cast_mul, inv_cast, Rat.cast_natCast, Nat.cast_pow, Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (lv_le (Nat.le_add_right ..)) (by positivity)

/-- Take one length that is large enough for both the schemes and the obfuscators. -/
theorem families_run_on_machines : FamiliesRunOnMachines := fun _ _ _ _ _ _ _ small e o =>
  let ⟨c, e⟩ := encryption_by_machines (fun i ok => ⟨(small i ok).1, (small i ok).2.2⟩) e
  let ⟨c', o⟩ := obfuscates small o 4
  ⟨c + c', c + c' + 4, e _ (Nat.le_add_right ..), o _ (Nat.le_add_left ..)⟩

end Pke.GeneralProof
