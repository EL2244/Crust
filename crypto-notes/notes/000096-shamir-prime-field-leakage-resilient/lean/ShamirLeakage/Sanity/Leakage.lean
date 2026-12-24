import ShamirLeakage.Attacks.Certain
import ShamirLeakage.Attacks.OtherCodes
import ShamirLeakage.Sanity.Sharing

/-!
# The adversaries can do what they should, and no statement about them is vacuous

No main theorem depends on this file. It answers the questions that a reader of the statements might ask.
-/

namespace ShamirLeakage.Sanity

open Finset Polynomial Attacks

variable {F : Type} {n t θ m : ℕ} {ε : ℝ}

theorem arcFactor_one : arcFactor 1 = 2 / Real.pi := by simp [arcFactor]

/-- A field of characteristic two has an additive bit that `BinaryFieldsFail` can reveal. -/
theorem exists_additive_bit [Field F] [CharP F 2] : ∃ bit : F →+ ZMod 2, bit 1 ≠ bit 0 := by
  let := ZMod.algebra F 2
  obtain ⟨bit, one⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero' F)
  exact ⟨bit.toAddMonoidHom, by simp [one]⟩

/-- The points have to be nonzero: one bit from a party at the point `0` tells two secrets apart. -/
theorem advantage_eq_one_of_point_zero [Field F] [Finite F] {z : Fin n → F} {i : Fin n} (zero : z i = 0) :
    ∃ L : Leakage F n 1, (shamir t z).advantage L 1 0 = 1 := by
  classical
  refine ⟨fun _ x _ => x = 1, statDist_map_eq_one fun x hx x' hx' same => ?_⟩
  obtain ⟨a, rfl⟩ := mem_support_law.1 hx
  obtain ⟨a', rfl⟩ := mem_support_law.1 hx'
  simpa [zero] using congrFun₂ same i 0

open Filter Real in
/-- Whatever the constant `a` is, `VanishingRatio` applies to one bit and to thresholds below any fraction of `n`. For
the statements at a constant ratio, see `Resilience.eventually_ample`. -/
theorem vanishing_ratio_applies (a : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, a * n / logb 2 (logb 2 n) ≤ β * n ∧ 1 ≤ √(logb 2 n) / 2 := by
  have log := (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have loglog := (tendsto_logb_atTop one_lt_two).comp log
  filter_upwards [log.eventually_ge_atTop 4, loglog.eventually_ge_atTop (a / β), loglog.eventually_gt_atTop 0]
    with n four big pos
  refine ⟨(div_le_iff₀ pos).2 ?_, (one_le_div two_pos).2 (le_sqrt_of_sq_le (by norm_num; exact four))⟩
  nlinarith [(div_le_iff₀ hβ).1 big, n.cast_nonneg (α := ℝ)]

/-! ## Adaptive adversaries -/

/-- Corrupt the listed parties, and then ask a list of questions that depends on their shares. -/
def corruptThenAsk : List (Fin n) → (List F → List (Fin n × (F → Bool))) → Adversary F n
  | [], questions => (questions []).foldr (fun q rest => .ask q.1 q.2 fun _ => rest) .stop
  | i :: parties, questions => .corrupt i fun y => corruptThenAsk parties fun ys => questions (y :: ys)

theorem view_corruptThenAsk (x : Fin n → F) (parties : List (Fin n)) (questions : List F → List (Fin n × (F → Bool))) :
    (corruptThenAsk parties questions).shares x = parties.map x ∧
      (corruptThenAsk parties questions).bits x = (questions (parties.map x)).map fun q => q.2 (x q.1) := by
  induction parties generalizing questions with
  | nil =>
    rw [corruptThenAsk, List.map_nil]
    induction questions [] <;> simp [Adversary.shares, Adversary.bits, *]
  | cons i parties ih => simp [corruptThenAsk, Adversary.shares, Adversary.bits, ih]

/-- An adaptive adversary with `n m` questions is at least as strong as local leakage of `m` bits from each share. -/
theorem resilient_of_adaptivelyResilient {S : Scheme F n} (h : S.AdaptivelyResilient θ (n * m) ε) :
    S.Resilient θ m ε := by
  intro Θ hΘ L s s' view
  have : Nonempty F := ⟨s⟩
  let known (ys : List F) (j : Θ) : F := Function.invFun (Θ.toList.map ·) ys j
  have known_eq (x : Fin n → F) : known (Θ.toList.map x) = fun j : Θ => x j := funext fun j =>
    List.map_inj_left.1 (Function.invFun_eq (f := (Θ.toList.map ·)) ⟨x, rfl⟩) j (mem_toList.2 j.2)
  let A := corruptThenAsk Θ.toList fun ys =>
    (univ : Finset (Fin n × Fin m)).toList.map fun q => (q.1, fun y => L (known ys) q.1 y q.2)
  let answers (x : Fin n → F) := ((), A.shares x, A.bits x)
  have determined (x x') (same : answers x = answers x') : view x = view x' := by
    simp only [answers, A, view_corruptThenAsk, Prod.mk.injEq, true_and] at same
    obtain ⟨shares, bits⟩ := same
    simp only [view, ← known_eq, shares] at bits ⊢
    simpa [funext_iff] using bits
  have decoded (s) : (S s).map view = ((S s).map answers).map fun v => view (Function.invFun answers v) := by
    rw [Law.map_map]
    exact Law.map_congr _ fun x => determined _ _ (Function.invFun_eq ⟨x, rfl⟩).symm
  rw [decoded, decoded]
  exact (statDist_map_le _ _ _).trans (h Unit (.pure ()) (fun _ => A) (by simp [A, view_corruptThenAsk, hΘ]) s s')

/-- An adversary who corrupts `t` parties wins, even with no leakage. -/
theorem not_resilient [Field F] [Finite F] {z : Fin n → F} (hz : ValidPoints z) (pos : 1 ≤ t) (le : t ≤ n)
    (hε : ε < 1) : ¬(shamir t z).Resilient t 0 ε := fun h => by
  obtain ⟨T, rfl⟩ := exists_parties le
  refine ((h T le_rfl (fun _ _ _ _ => true) 1 0).trans_lt hε).ne (statDist_map_eq_one fun x hx x' hx' same => ?_)
  apply one_ne_zero' F
  rw [← sum_weight_mul hz pos hx, ← sum_weight_mul hz pos hx']
  exact sum_congr rfl fun i hi => congrArg _ (congrFun (Prod.mk.inj same).1 ⟨i, hi⟩)

theorem not_adaptivelyResilient [Field F] [Finite F] {z : Fin n → F} (hz : ValidPoints z) (pos : 1 ≤ t) (le : t ≤ n)
    (hε : ε < 1) : ¬(shamir t z).AdaptivelyResilient t 0 ε :=
  fun h => not_resilient hz pos le hε (resilient_of_adaptivelyResilient (by simpa))

/-- Repair schemes exist: download `t` whole symbols, of `m` bits each. So `RepairBandwidth` is tight up to a constant
when `p` is polynomial in `n`. -/
theorem exists_repair {p : ℕ} [Fact p.Prime] (hm : p ≤ 2 ^ m) (le : t ≤ n) (z₀ : ZMod p) {z : Fin n → ZMod p}
    (hz : Function.Injective z) :
    ∃ (A : Adversary (ZMod p) n) (decode : List Bool → ZMod p), (∀ x, (A.bits x).length = t * m) ∧
      ∀ f : (ZMod p)[X], f.natDegree < t →
        A.shares (fun i => f.eval (z i)) = [] ∧ decode (A.bits fun i => f.eval (z i)) = f.eval z₀ := by
  obtain ⟨T, rfl⟩ := exists_parties le
  obtain ⟨binary⟩ : Nonempty (ZMod p ↪ Fin m → Bool) := Function.Embedding.nonempty_of_card_le (by simpa)
  let A := corruptThenAsk [] fun _ => (T ×ˢ univ).toList.map fun q => (q.1, fun y => binary y q.2)
  let Consistent (bits : List Bool) (g : (ZMod p)[X]) := g.natDegree < #T ∧ (A.bits fun i => g.eval (z i)) = bits
  refine ⟨A, fun bits => (Classical.epsilon (Consistent bits)).eval z₀, by simp [A, view_corruptThenAsk],
    fun f hf => ⟨by simp [A, view_corruptThenAsk], congrArg _ ?_⟩⟩
  obtain ⟨hg, same⟩ := Classical.epsilon_spec (p := Consistent (A.bits fun i => f.eval (z i))) ⟨f, hf, rfl⟩
  generalize Classical.epsilon (Consistent (A.bits fun i => f.eval (z i))) = g at hg same ⊢
  simp only [A, view_corruptThenAsk, List.map_map, List.map_inj_left] at same
  exact eq_of_degrees_lt_of_eval_index_eq T hz.injOn (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt hg))
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt hf))
    fun i hi => binary.injective (funext fun b => same (i, b) (by simpa))

/-! ## The scheme of an MDS code -/

/-- Massey's scheme: the shares of `s` are the rest of a uniform codeword that begins with `s`. -/
noncomputable def massey [Field F] [Finite F] (code : LinearCode F (Fin (n + 1))) : Scheme F n :=
  fun s => ((unif code).cond (·.val 0 = s)).map fun x i => x.val i.succ

/-- In an MDS code any `t` coordinates take all values. In particular, every secret has a sharing. -/
theorem exists_codeword [Field F] {code : LinearCode F (Fin n)} (mds : IsMDS code t) (le : t ≤ n)
    {S : Finset (Fin n)} (few : #S ≤ t) (y : Fin n → F) : ∃ x ∈ code, ∀ i ∈ S, x i = y i := by
  obtain ⟨T, sub, -, hT⟩ := exists_subsuperset_card_eq (n := t) (subset_univ S) few (by simpa)
  obtain ⟨x, hx⟩ := (mds T hT).2 fun i => y i
  exact ⟨x, x.2, fun i hi => congrFun hx ⟨i, sub hi⟩⟩

theorem massey_eq_law [Field F] [Finite F] {code : LinearCode F (Fin (n + 1))} {s : F}
    [Nonempty {x : code // x.val 0 = s}] :
    massey code s = law fun (x : {x : code // x.val 0 = s}) i => x.val.val i.succ := by
  rw [massey, unif_cond_eq_law, law_map]

/-- The scheme of an MDS code has threshold `t`: any `t - 1` shares are uniform, and any `t` determine the secret. -/
theorem massey_threshold [Field F] [Finite F] {code : LinearCode F (Fin (n + 1))} (mds : IsMDS code t) (pos : 1 ≤ t)
    (le : t ≤ n) : (∀ s, (massey code s).KWiseUniform (t - 1)) ∧ ∀ T : Finset (Fin n), #T = t → ∀ s s',
      ∀ x ∈ (massey code s).support, ∀ x' ∈ (massey code s').support, (∀ i ∈ T, x i = x' i) → s = s' := by
  classical
  have sharing (s : F) : Nonempty {x : code // x.val 0 = s} :=
    let ⟨x, mem, hx⟩ := exists_codeword mds (Nat.le_succ_of_le le) (S := {0}) (by simpa) fun _ => s
    ⟨⟨x, mem⟩, hx 0 (by simp)⟩
  refine ⟨fun s S few => ?_, fun T hT s s' x hx x' hx' same => ?_⟩
  · rw [massey_eq_law, law_map]
    refine law_eq_unif_of_symm fun a b => ?_
    obtain ⟨w, mem, hw⟩ := exists_codeword mds (Nat.le_succ_of_le le) (S := insert 0 (S.map (Fin.succEmb n)))
      ((card_insert_le ..).trans (by rw [card_map]; omega))
      (Fin.cons 0 fun i => if h : i ∈ S then a ⟨i, h⟩ - b ⟨i, h⟩ else 0)
    have zero : w 0 = 0 := hw 0 (by simp)
    have step (i : S) : w i.val.succ = a i - b i := by simpa using hw i.val.succ (by simp)
    refine ⟨(Equiv.addRight (⟨w, mem⟩ : code)).subtypeEquiv (by simp [zero]), fun x => ?_⟩
    simp [funext_iff, step, ← eq_sub_iff_add_eq]
  · rw [massey_eq_law] at hx hx'
    obtain ⟨c, rfl⟩ := mem_support_law.1 hx
    obtain ⟨c', rfl⟩ := mem_support_law.1 hx'
    have := (mds (T.map (Fin.succEmb n)) (by simpa)).1 (a₁ := c.val) (a₂ := c'.val) (funext fun ⟨i, hi⟩ => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact same j hj)
    rw [← c.2, ← c'.2, this]

/-- Shamir's scheme is the scheme of an MDS code, so `OtherCodesFail` is about a class that contains it. -/
theorem exists_massey_eq_shamir [Field F] [Finite F] {z : Fin n → F} (hz : ValidPoints z) (pos : 1 ≤ t) :
    ∃ code : LinearCode F (Fin (n + 1)), IsMDS code t ∧ massey code = shamir t z := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨points, zero, succ, distinct⟩ : ∃ points : Fin (n + 1) → F,
      points 0 = 0 ∧ (∀ i : Fin n, points i.succ = z i) ∧ Function.Injective points :=
    ⟨Fin.cons 0 z, rfl, fun _ => rfl, Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hz.2 i hi, hz.1⟩⟩
  obtain ⟨values, value⟩ : ∃ values : degreeLT F t →ₗ[F] Fin (n + 1) → F, ∀ f i, values f i = f.val.eval (points i) :=
    ⟨(LinearMap.pi fun i => leval (points i)).domRestrict _, fun _ _ => rfl⟩
  refine ⟨LinearMap.range values, fun T hT => ⟨?_, fun y => ?_⟩, funext fun s => ?_⟩
  · subst hT
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩ same
    obtain rfl : f = g := Subtype.ext (eq_of_degrees_lt_of_eval_index_eq T distinct.injOn (mem_degreeLT.1 f.2)
      (mem_degreeLT.1 g.2) fun i hi => by simpa only [value] using congrFun same ⟨i, hi⟩)
    rfl
  · subst hT
    let r i := if h : i ∈ T then y ⟨i, h⟩ else 0
    exact ⟨⟨_, ⟨_, mem_degreeLT.2 (Lagrange.degree_interpolate_lt r distinct.injOn)⟩, rfl⟩,
      funext fun i => (value ..).trans ((Lagrange.eval_interpolate_at_node r distinct.injOn i.2).trans (dite_eq_left i.2))⟩
  · have uniform : law values.rangeRestrict = unif (LinearMap.range values) :=
      law_of_surjective values.rangeRestrict.toAddMonoidHom values.surjective_rangeRestrict
    rw [shamir_eq_conditioned pos, randomPoly_eq, massey, ← uniform, law, law, Law.cond_map, Law.cond_map, Law.map_map,
      Law.map_map]
    simp only [LinearMap.rangeRestrict, LinearMap.codRestrict_apply, value, zero, succ]

/-- `OtherCodesFail` in the terms of the main theorem: one bit from each share gives advantage one. -/
theorem massey_advantage_eq_one (pos : 1 ≤ t) (small : t ≤ (6 / 10 ^ 7 * n : ℝ)) {p : ℕ} [Fact p.Prime]
    (hp : (n + 1).choose t + 1 < p) : ∃ code : LinearCode (ZMod p) (Fin (n + 1)), IsMDS code t ∧
      ∃ (L : Leakage (ZMod p) n 1) (s s' : ZMod p), (massey code).advantage L s s' = 1 := by
  obtain ⟨code, L, mds, differ⟩ := other_codes_fail n t pos small p hp
  have le : t ≤ n + 1 := by exact_mod_cast (by linarith [n.cast_nonneg (α := ℝ)] : (t : ℝ) ≤ n + 1)
  have sharing {s x} (hx : x ∈ (massey code s).support) : ∃ c : code, c.val 0 = s ∧ (fun i => c.val i.succ) = x := by
    obtain ⟨c, hc, shares⟩ := Law.mem_support_map.1 hx
    obtain ⟨w, mem, secret⟩ := exists_codeword mds le (S := {0}) (by simpa) fun _ => s
    exact ⟨c, ((Law.mem_support_cond (pr_unif_pos ⟨⟨w, mem⟩, secret 0 (by simp)⟩)).1 hc).2, shares⟩
  refine ⟨code, mds, fun i x _ => L i x, 0, ((p - 1) / 2 : ℕ), statDist_map_eq_one fun x hx x' hx' same => ?_⟩
  obtain ⟨c, secret, rfl⟩ := sharing hx
  obtain ⟨c', secret', rfl⟩ := sharing hx'
  obtain ⟨i, hi⟩ := differ c c.2 c' c'.2 secret secret'
  exact hi (congrFun₂ same i 0)

end ShamirLeakage.Sanity
