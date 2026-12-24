import StatisticalDifference.Oracle.Polarization
import StatisticalDifference.Oracle.Queries
import StatisticalDifference.Statements
import StatisticalDifference.UpperBound.Fast
import Shared.Probability.Coupling

/-!
# A black-box polarization (the end of Section 6)

Forming the entropy gap and hashing it are both done by one machine, which sees the combination and the sizes but has the two
functions only as an oracle. Its running time bounds the number of its queries and the length of its output.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- The pair as an oracle that answers `(b, r, i)` with bit `i` of `C_b(r)`. -/
def FunctionPair.oracle {m : ℕ} (C : FunctionPair m) (z : F2 × List F2 × ℕ) : F2 :=
  (List.ofFn (C (z.1, fun j => z.2.1.getD j 0))).getD z.2.2 0

variable {ι : Type} {e : ι → Tree} {m : ι → ℕ} {b : ι → F2}

theorem FunctionPair.otime_apply (C : ∀ a, FunctionPair (m a)) {r : ∀ a, Str (m a)} (hb : PTime e b) (hr : PTime e r) :
    OTime e (fun a => C a (b a, r a)) fun a => (C a).oracle := by
  have hm : PTime e m := .of_listed_fin hr.listed
  have question : PTime (ext e fun a => Fin (m a)) fun p => (b p.1, List.ofFn (r p.1), p.2.val) := by ptime
  have answer : OTime (ext e fun a => Fin (m a)) (fun p => C p.1 (b p.1, r p.1) p.2) fun p => (C p.1).oracle :=
    (OTime.ask (O := fun p : Σ a, Fin (m a) => (C p.1).oracle) question).congr fun p => by simp [FunctionPair.oracle]
  exact otime_table (f := fun a => C a (b a, r a)) (O := fun a => (C a).oracle) (.fin hm) answer

/-- With the oracle, one can draw an output of either function. -/
theorem FunctionPair.osample_output (C : ∀ a, FunctionPair (m a)) (hm : PTime e m) (hb : PTime e b) :
    OSample e (fun a => (C a).output (b a)) fun a => (C a).oracle :=
  ⟨m, fun a r => C a (b a, r), hm, otime_apply (fun p : Σ a, Str (m a) => C p.1) hb.weaken .var, fun _ => rfl⟩

variable [Coded ι]

/-- The code of a parameter `i` and a pair of functions, which shows nothing of the functions. -/
def visible (m : ι → ℕ) (a : Σ i, FunctionPair (m i)) : Tree := enc a.1

/-- What is sampled in polynomial time, with the pair as an oracle, is drawn with polynomially many queries. -/
theorem OSample.drawnWithQueries {μ : (Σ i, FunctionPair (m i)) → Law Tree} (h : OSample (visible m) μ fun a => a.2.oracle) :
    ∃ q : ι → ℕ, PBound enc q ∧ ∀ i, DrawnWithQueries (fun C => μ ⟨i, C⟩) (q i) := by
  obtain ⟨r, ⟨c, enough⟩, sampler⟩ := h.more_coins
  let coins (i : ι) := (codeLength i + 1) ^ c
  obtain ⟨g, hg, draws⟩ := sampler (fun a => coins a.1) fun a => by simpa only [coins, codeLength_eq, visible] using enough a
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := ext (visible m) fun a => Str (coins a.1)) hg
  obtain ⟨n, hn, short⟩ := (PSample.law (e := enc) (f := fun i (ρ : Str (coins i)) => (enc i).node (enc ρ))
    (by unfold coins; ptime) PTree.self).exists_codeLength_le
  obtain ⟨d, few⟩ := drawnWithQueries_of_isPolyTime hM
  refine ⟨_, hn.succ.pbound.pow d, fun i => ?_⟩
  have same (C : FunctionPair (m i)) : μ ⟨i, C⟩ = (law fun ρ : Str (coins i) => (enc i).node (enc ρ)).map (M.run C.oracle) :=
    (draws ⟨i, C⟩).trans (congrArg law (funext fun ρ => (run ⟨⟨i, C⟩, ρ⟩).symm))
  simpa only [same] using few FunctionPair.oracle _
    (fun z => (HasQueries.query _).map fun y : Str (m i) => (List.ofFn y).getD z.2.2 0) (short i)

/-- A separating combination gives a black-box polarization whose cost is polynomial in the combination, `m` and `k`. -/
theorem hasBlackBoxPolarization_of_separates : ∃ d : ℕ, ∀ (c : Combination) (α β : ℝ) (m k : ℕ), c.Separates α β →
    ∀ q ≥ (codeLength (c, m, k) + 1) ^ d, HasBlackBoxPolarization α β (1 / 2 ^ k) m q q := by
  let m (i : Combination × ℕ × ℕ) := i.2.1
  have shown : PTime (visible m) fun a => a.1 := PTree.self
  have value : OEntropy (visible m) (fun a => a.1.1.value a.2.output) fun a => a.2.oracle :=
    Combination.oentropy_value
      (FunctionPair.osample_output (fun p : Σ _ : Σ i, FunctionPair (m i), F2 => p.1.2) shown.snd.fst.weaken .var) shown.fst
  obtain ⟨distance, ⟨l, D, -, hD, eq⟩, polarized⟩ := value.polarize shown.snd.snd
  have side (b : F2) := OSample.drawnWithQueries (m := m)
    ((hD.pull (e' := visible m) (fun a => ⟨a, b⟩) (PTree.self.node (.const (enc b)))).map (fun _ y => enc y) PTree.self.snd)
  obtain ⟨q₀, h₀, drawn₀⟩ := side 0
  obtain ⟨q₁, h₁, drawn₁⟩ := side 1
  obtain ⟨d, bound⟩ := h₀.add h₁
  refine ⟨d, fun c α β n k separates q large => ?_⟩
  have le : q₀ (c, n, k) + q₁ (c, n, k) ≤ q := (bound _).trans (by rwa [← codeLength_eq])
  refine ((drawn₀ (c, n, k)).mono (by omega)).hasBlackBoxPolarization ((drawn₁ (c, n, k)).mono (by omega)) fun C => ?_
  rw [statDist_map_of_injective _ _ enc_injective, eq]
  exact ⟨fun far => (polarized ⟨(c, n, k), C⟩).1 ((separates _ C.output).1 far),
    fun near => (polarized ⟨(c, n, k), C⟩).2 ((separates _ C.output).2 near)⟩

theorem black_box_polarization : BlackBoxPolarization := by
  obtain ⟨c, -, ⟨s, small⟩, separates⟩ := exists_fast_combination
  obtain ⟨d, polarize⟩ := hasBlackBoxPolarization_of_separates
  refine ⟨(s + 3) * d, fun t m k => polarize (c t) _ _ m k (separates t) _ ?_⟩
  have pos : 0 < t.cost := Nat.ceil_pos.2 (div_pos (by positivity) (sub_pos.2 (Rat.cast_lt.2 t.gap)))
  obtain ⟨B, hB⟩ : ∃ B, B = t.cost + m + k + 1 := ⟨_, rfl⟩
  have combination : codeLength (c t) ≤ B ^ (s + 1) :=
    (small t).trans ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) s.le_succ))
  have sizes : B ≤ B ^ (s + 1) := Nat.le_self_pow s.succ_ne_zero B
  have room : B ^ (s + 1) * 2 ^ 2 ≤ B ^ (s + 3) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)).trans_eq (pow_add B (s + 1) 2).symm
  have length : codeLength (c t, m, k) = codeLength (c t) + ((2 * m + 1) + (2 * k + 1) + 1) + 1 := by
    simp only [codeLength_eq, ← size_enc_nat]
    rfl
  rw [← hB, pow_mul]
  exact Nat.pow_le_pow_left (by omega) d

end StatisticalDifference
