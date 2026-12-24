import ApproximateObfuscation.Background.Oracles
import Shared.Cryptography.EfficientIndependence
import Shared.Cryptography.Ideal.Feistel

/-!
# Tables of indistinguishable samples

If two samplable laws are indistinguishable, then so are two exponentially large tables of independent samples, given as
oracles. We use the small-range distributions of Zhandry: hash each query to one of polynomially many buckets, and answer with
the sample in that bucket. This reduction keeps no state, and a test notices it only if two of its queries share a bucket.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Function Filter

section OneLength
variable {X B Y : Type} [Finite X] [Fintype B] [Nonempty B] {q : ℕ}

/-- A table with one sample of `μ` for each bucket, where the bucket of a query is given by a function drawn from `hash`. -/
def smallRange (hash : Law (X → B)) (μ : Law Y) : Law (X → Y) := (μ.iid B).bind fun y => hash.map fun h x => y (h x)

theorem queryIndist_smallRange_randomOracle (μ : Law Y) :
    QueryIndist q (q ^ 2 / Fintype.card B) (smallRange (randomOracle X B) μ) (μ.iid X) := by
  classical
  refine .of_agrees (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) fun τ short _ _ _ => ?_
  let s := (τ.map Prod.fst).toFinset
  have few : s.card ≤ q := (List.toFinset_card_le _).trans (by simpa using short)
  have collision : ((randomOracle X B).pr fun h => ¬Set.InjOn h s) ≤ q ^ 2 / Fintype.card B := by
    refine (pr_not_injOn_le _ s (fun h : X → B => h) (p := 1 / Fintype.card B) fun x _ x' _ ne => ?_).trans ?_
    · rw [randomOracle, unif_fun, Law.pr_pi_update _ x]
      simp only [update_self, update_of_ne ne.symm, pr_unif_eq, Law.ex_const, le_rfl]
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left few 2))
        (Nat.cast_nonneg _)
  have same (h : X → B) (injective : Set.InjOn h s) :
      ((μ.iid B).pr fun y => Agrees (fun x => y (h x)) τ) = (μ.iid X).pr (Agrees · τ) :=
    congrArg (·.pr fun z : s → Y => ∀ p (mem : p ∈ τ), z ⟨p.1, List.mem_toFinset.2 (List.mem_map_of_mem mem)⟩ = p.2)
      ((Law.pi_map_comp (fun _ : B => μ) (e := fun x : s => h x) fun x x' eq => Subtype.ext (injective x.2 x'.2 eq)).trans
        (Law.pi_map_comp (fun _ : X => μ) (e := fun x : s => x.val) Subtype.val_injective).symm)
  rw [Law.pr_not] at collision
  calc _ ≤ ((randomOracle X B).pr fun h => Set.InjOn h s) * (μ.iid X).pr (Agrees · τ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg _ _)
    _ ≤ (randomOracle X B).ex fun h => (μ.iid B).pr fun y => Agrees (fun x => y (h x)) τ := by
        rw [(randomOracle X B).pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun h => ?_
        split_ifs with injective
        · rw [one_mul, same h injective]
        · exact (zero_mul _).trans_le (Law.pr_nonneg _ _)
    _ = _ := Law.ex_comm (randomOracle X B) (μ.iid B) _

/-- With a `q`-wise independent hash, `q` queries hardly tell the small table from the large one. -/
theorem queryIndist_smallRange {hash : Law (X → B)} (independent : hash.KWiseUniform q) (μ : Law Y) :
    QueryIndist q (q ^ 2 / Fintype.card B) (smallRange hash μ) (μ.iid X) :=
  have same : QueryIndist q 0 (smallRange hash μ) (smallRange (randomOracle X B) μ) := .bind _ fun y =>
    QueryIndist.map (c := 1) ((queryIndist_of_kWiseUniform independent).mono q.mul_one.le le_rfl)
      fun x => (HasQueries.query x).map y
  (same.trans (queryIndist_smallRange_randomOracle μ)).mono le_rfl (zero_add _).le

end OneLength

variable {𝒜 : Attackers} {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {μ ν : ∀ n, Law (Y n)}

/-- Polynomially many samples are replaced one at a time. -/
theorem Attackers.Indist.iid [∀ n, Fintype (X n)] (h : 𝒜.Indist μ ν) (hμ : Samplable μ) (hν : Samplable ν)
    (hX : Listed enc X) : 𝒜.Indist (fun n => (μ n).iid (X n)) fun n => (ν n).iid (X n) := by
  classical
  obtain ⟨φ, hφ, hφ'⟩ := hX.exists_equivFin
  let entry (n i : ℕ) (x : X n) := if (φ n x).val < i then ν n else μ n
  have step (n i : ℕ) (j : Fin (Fintype.card (X n))) (near : i = j ∨ i = j + 1) : Law.pi (entry n i) =
      (entry n i ((φ n).symm j)).bind fun y => (Law.pi (entry n j)).map fun ys => update ys ((φ n).symm j) y := by
    refine Eq.trans (congrArg Law.pi (eq_update_iff.2 ⟨rfl, fun x ne => if_congr ?_ rfl rfl⟩))
      ((Law.pi_update (entry n j) ((φ n).symm j) _).trans (Law.bind_comm ..))
    have : (φ n x).val ≠ j := fun eq => ne ((φ n).eq_symm_apply.2 (Fin.ext eq))
    omega
  refine (h.hybrid (fun n i => Law.pi (entry n i)) (.fintypeCard hX)
    (fun n j y => (Law.pi (entry n j)).map fun ys => update ys ((φ n).symm j) y)
    (by simp only [entry]; efficient [hμ.call, hν.call])
    (fun n j => (step n _ j (.inl rfl)).trans (by simp [entry]))
    fun n j => (step n _ j (.inr rfl)).trans (by simp [entry])).congr (by simp [entry]) (by simp [entry])

/-- **Indistinguishable samples give indistinguishable tables.** -/
theorem Attackers.Indist.tables [∀ n, Finite (X n)] (h : 𝒜.Indist μ ν) (hμ : Samplable μ) (hν : Samplable ν)
    (hX : Bounded enc X) : 𝒜.OracleIndist (fun n => (μ n).iid (X n)) fun n => (ν n).iid (X n) := by
  refine fun e he D hD => negligible_def.2 fun c => ?_
  obtain ⟨q, ⟨b, below⟩, few⟩ := hD.few
  -- There are enough buckets to make the error of each small table at most `1 / (3 n ^ c)`.
  obtain ⟨t, ht, buckets, many⟩ :
      ∃ t : ℕ → ℕ, PTime enc t ∧ (PBound enc fun n => 2 ^ t n) ∧ ∀ n, poly b n ^ 2 * (3 * n ^ c) ≤ 2 ^ t n :=
    ⟨fun n => Nat.clog 2 (poly b n ^ 2 * (3 * n ^ c)), by ptime, by ptime, fun _ => Nat.le_pow_clog one_lt_two _⟩
  obtain ⟨m, hash, hm, hhash, independent⟩ := exists_ptime_kWiseUniform hX (PTime.poly b .self) ht
  have small : 𝒜.OracleIndist (fun n => smallRange (law (hash n)) (μ n)) fun n => smallRange (law (hash n)) (ν n) :=
    OracleIndist.of_indist ((h.iid hμ hν (X := fun n => Str (t n)) (.cube ht buckets)).bind
      (f := fun n y => law fun seed : Str (m n) => (y, seed)) (by efficient)) (F := fun n p x => p.1 (hash n p.2 x))
      (by efficient)
  filter_upwards [((small e he D hD).poly_mul (.const 3)).abs_le_inv_pow c, eventually_gt_atTop 0] with n middle pos
  have close (π : Law (Y n)) : |gap (D n) (smallRange (law (hash n)) π) (π.iid (X n))| ≤ 1 / (n : ℝ) ^ c / 3 := by
    refine few n _ _ _ ((queryIndist_smallRange (independent n) π).mono (below n) ?_)
    rw [show Fintype.card (Str (t n)) = 2 ^ t n by simp, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm _ (3 : ℝ)]
    exact_mod_cast many n
  have left := abs_le.1 (close (μ n))
  have right := abs_le.1 (close (ν n))
  have middle := abs_le.1 middle
  simp only [gap, Nat.cast_ofNat] at left right middle ⊢
  exact abs_le.2 ⟨by linarith [left.2, right.1, middle.1], by linarith [left.1, right.2, middle.2]⟩

end ApproximateObfuscation
