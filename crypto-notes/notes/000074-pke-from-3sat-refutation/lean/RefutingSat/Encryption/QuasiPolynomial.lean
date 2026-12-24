import RefutingSat.Statements.PartTwo
import Bridges.ThreeXors.Conclusions
import Shared.LinearAlgebra.GrowthTactic
import ThreeXors.Statements.GeneralTheorem

/-!
# The scheme of *Three XORs* at quasi-polynomial levels

Theorem 7.7 gives one scheme for each scale `m`, which runs in time `2 ^ O(m)`. At the security parameter `t` we take
the scale `log t` plus a constant.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter Bridges

/-- A call to an algorithm of *Three XORs*, on an index for which its running time is affordable. -/
theorem ptime_runs {ι γ : Type} {e : γ → Tree} {Ok : ι → Prop} {args : ι → List ℕ} {n a b : ι → ℕ}
    {f : ∀ i, Str (a i) → Str (b i)} (h : Generic.Runs Ok args n (a := a) (b := b) f) (i : γ → ι) (ok : ∀ c, Ok (i c))
    (hargs : PTime e fun c => args (i c)) (time : PBound e fun c => 2 ^ n (i c)) (hb : PTime e fun c => b (i c))
    {x : ∀ c, Str (a (i c))} (hx : PTime e x) : PTime e fun c => f (i c) (x c) := by
  classical
  refine (ptime_ofList (y := fun c => toList (f (i c) (x c))) hb ?_).congr fun _ => (ofList_toList _).symm
  obtain ⟨M, k, runs⟩ := h
  have finite {X : Type} (h : ThreeXors.Finite X) : Finite X :=
    let ⟨l, hl⟩ := h
    Finite.of_surjective l.get fun a => List.get_of_mem (hl a)
  have := finite M.finite.1
  have := finite M.finite.2.1
  have := finite M.finite.2.2
  have readable : Function.Injective M.out := Bool.injective_iff.2 M.readable
  have unary {l : γ → List ℕ} (hl : PTime e l) :
      PTime e fun c => (l c).flatMap fun k => List.replicate k true ++ [false] := by ptime
  refine ptime_of_stackMachine (T := fun c => 2 ^ (k * n (i c))) M.prog M.main M.init M.inp readable
    ((unary hargs).append (ptime_toList hx)) (time.two_pow_of_le_mul k fun _ => le_rfl) fun c => ?_
  have run := runs (i c) (ok c) (x c)
  rwa [after_eq M, str_eq (x c), str_eq (f (i c) (x c))] at run

variable {κ c₀ W j : ℕ}

/-- The algorithms at the scale `log t + 1 + c₀` run in polynomial time. -/
theorem polyTime_of_runs {Ok : ℕ × ℕ × ℕ → Prop} {a b : ℕ × ℕ × ℕ → ℕ} {f : ∀ i, Str (a i) → Str (b i)}
    (h : Generic.Runs Ok (fun (W, j, m) => [W, j, m]) (fun (_, j, m) => Generic.U κ j ^ 2 * m) (a := a) (b := b) f)
    (ok : ∀ t : ℕ, Ok (W, j, t.log2 + 1 + c₀)) (la lb : ThreeXors.Len) (ha : ∀ t, a (W, j, t.log2 + 1 + c₀) = la.eval t)
    (hb : ∀ t, b (W, j, t.log2 + 1 + c₀) = lb.eval t) : ThreeXors.PolyTime _ _ fun t => f (W, j, t.log2 + 1 + c₀) := by
  let e := ext enc fun t : ℕ => Str (a (W, j, t.log2 + 1 + c₀))
  have length (l : ThreeXors.Len) : PTime e fun p => l.eval p.1 := ptime_len l PTime.self.weaken
  exact polyTime_of_ptime la lb ha hb (ptime_runs (e := e) h (fun p => (W, j, p.1.log2 + 1 + c₀)) (fun p => ok p.1)
    (.cons (.const W) (.cons (.const j) (.cons (length (.add (.add (.log2 .var) (.const 1)) (.const c₀))) (.const []))))
    ((length (.pow (.mul (.pow2above .var) (.const (2 ^ c₀))) (Generic.U κ j ^ 2))).congr fun p => by
      simp only [ThreeXors.Len.eval, ← pow_add, ← pow_mul, Nat.mul_comm (Generic.U κ j ^ 2)]).pbound
    ((length lb).congr fun p => hb p.1) .var)

/-- If, for some `β' ≥ max 1 β`, the hypothesis of the general construction holds at every level `O(z ^ β')`, there is
encryption at the exponent `β`. -/
theorem encryption_at_exponent (construction : Generic.Construction κ c₀) (setting : Generic.Setting c₀ W j) {β β' : ℝ}
    (one : 1 ≤ β') (le : β ≤ β')
    (holds : ∀ C : ℕ, ∀ᶠ z : ℕ in atTop, ∀ L : ℕ, L ≤ C * (z : ℝ) ^ β' → Generic.Hypothesis κ W j z L) :
    CCAEncryptionExists (AtExponent β) := by
  obtain ⟨a₀, a, ⟨E, key, encrypt, decrypt, spec⟩, -⟩ := construction
  have ok (t : ℕ) : Generic.Setting c₀ W j ∧ c₀ ≤ t.log2 + 1 + c₀ := ⟨setting, by omega⟩
  let l : ThreeXors.Len := .pow (.mul (.pow2above .var) (.const (2 ^ c₀))) (a₀ * Generic.U κ j ^ 2)
  have lengths (t : ℕ) := (spec (W, j, t.log2 + 1 + c₀) (ok t)).1
  simp only [show ∀ t : ℕ, 2 ^ (a₀ * (Generic.U κ j ^ 2 * (t.log2 + 1 + c₀))) = l.eval t from fun t => by
    simp only [l, ThreeXors.Len.eval, ← pow_add, ← pow_mul]; congr 1; ring, List.forall_mem_cons] at lengths
  refine ⟨_, _, _, _, isEfficient_toEncryption (E := fun t => E (W, j, t.log2 + 1 + c₀))
    (polyTime_of_runs key ok l l (fun t => (lengths t).1) fun t => (lengths t).2.1)
    (polyTime_of_runs encrypt ok (.add (.add l (.const 1)) l) l
      (fun t => congrArg₂ (· + 1 + ·) (lengths t).2.1 (lengths t).2.2.1) fun t => (lengths t).2.2.2.1)
    (polyTime_of_runs decrypt ok (.add l l) (.const 2) (fun t => congrArg₂ (· + ·) (lengths t).1 (lengths t).2.2.2.1)
      fun _ => rfl) PTime.self, ?_⟩
  have below : ∀ᶠ m : ℕ in atTop, 3 * (m : ℝ) ^ β' ≤ 2 ^ m := by growth
  obtain ⟨m₀, large⟩ := eventually_atTop.1 (below.and (holds (a * (3 + Generic.U κ j ^ 2))))
  filter_upwards [eventually_ge_atTop (2 ^ m₀), eventually_ge_atTop 2] with t above two
  have t_pos : 0 < t := by omega
  have m_large : m₀ ≤ t.log2 + 1 + c₀ := by have := (Nat.le_log2 t_pos.ne').2 above; omega
  have log_le : Real.logb 2 t ≤ (t.log2 + 1 + c₀ : ℕ) := (Real.logb_lt_log2_add_one t).le.trans (by simp)
  have secure := (spec (W, j, t.log2 + 1 + c₀) (ok t)).2.2 (⌊Real.logb 2 t ^ β⌋₊ + 2)
  have m_pos : (1 : ℝ) ≤ (t.log2 + 1 + c₀ : ℕ) := Nat.one_le_cast.2 (by omega)
  refine secure_of_cca (T := 2 ^ (⌊Real.logb 2 t ^ β⌋₊ + 2)) ?_ (Nat.two_pow_pos _) (by simp only [pow_add]; omega)
  generalize t.log2 + 1 + c₀ = m at m_large log_le secure m_pos ⊢
  have log_large : 1 ≤ Real.logb 2 t := by
    simpa using Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast two : (2 : ℝ) ≤ t)
  have linear : (m : ℝ) ≤ m ^ β' := Real.self_le_rpow_of_one_le m_pos one
  have level : ((⌊Real.logb 2 t ^ β⌋₊ + 2 : ℕ) : ℝ) ≤ 3 * m ^ β' := by
    have := (Nat.floor_le (Real.rpow_nonneg (by linarith) β)).trans
      ((Real.rpow_le_rpow_of_exponent_le log_large le).trans (Real.rpow_le_rpow (by linarith) log_le (by linarith)))
    push_cast
    linarith
  refine secure (by exact_mod_cast level.trans (large m m_large).1) fun z mem => ?_
  have z_large : m ≤ z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.elim (·.ge) fun eq => eq ▸ Nat.le_mul_of_pos_left m (Nat.pow_pos (Nat.two_pow_pos j))
  refine (large z (by omega)).2 _ ?_
  calc _ ≤ (a : ℝ) * (3 * m ^ β' + Generic.U κ j ^ 2 * m ^ β') := by
        rw [Nat.cast_mul, Nat.cast_add _ (_ * _), Nat.cast_mul, Nat.cast_pow]
        gcongr
    _ = (a * (3 + Generic.U κ j ^ 2) : ℕ) * (m : ℝ) ^ β' := by push_cast; ring
    _ ≤ _ := by gcongr

end RefutingSat
