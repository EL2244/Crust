import TowerOpeningStatements
import RecursiveLevels
/-! The tower analysis against the last levels of the recursive design: what does not fit, and the join for rows of three words. -/
open Polynomial Finset Module PolyMultLevels FoldTowerTests
open scoped Classical NNReal
namespace TowerLevels

/-- Why the join needs `pack`. The hypothesis `hE` of `last_level`, `_dual`, `_tables` cannot hold if two entries
share a cell and the reading is injective, as when three words of `K` make one symbol of `F` and only symbols are
folded. After packing three words into one entry it can be met for every linear reading (`hE_true`). -/
theorem hE_false {B B₀ F J : Type} [Field B] [Field B₀] [Field F] [Algebra B F] [Algebra B₀ F] [Fintype F]
    [Fintype J] {H N : ℕ} (hH : 0 < H) {lv : FoldTowerTests.Level B F} (hJ : 2 ^ N < Fintype.card J)
    (idx : J → Fin N → Bool) {read : Table B₀ J H → lv.Row} (hr : read.Injective)
    (wt : lv.Side → Dual F (Tab N F[X])) :
    ¬ ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f) := fun hE => by
  obtain ⟨j, j', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simpa using hJ)
  let one : degreeLT B₀ H := ⟨1, mem_degreeLT.2 (by simpa using hH)⟩
  have em : ∀ i, embed (F := F) idx (Pi.single i one) = fun b => if idx i = b then 1 else 0 := fun i => by
    funext b
    rw [embed, sum_eq_single i]
    · simp [one]
    · intro i' _ h; simp [Pi.single_eq_of_ne h]
    · simp
  have := hr (funext fun I => (hE 0 (LinearMap.proj I) (Pi.single j one)).symm.trans
    (by rw [em, e, ← em]; exact hE 0 (LinearMap.proj I) (Pi.single j' one)))
  simpa [Pi.single_eq_of_ne ne, one, Subtype.ext_iff] using congrFun this j

/-- `Spread` is FALSE for numbers below `M` reduced modulo `N`, unless `N` divides `M` (one point). -/
theorem spread_false {N M : ℕ} (hN : 0 < N) (h : ¬ N ∣ M) :
    ¬ Spread fun (c : Fin M) (_ : Fin 1) => (⟨c % N, Nat.mod_lt _ hN⟩ : Fin N) := fun s => by
  have hM : 0 < M := Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero N)
  have lt : M / N * N < M := (Nat.div_mul_le_self M N).lt_of_ne fun e => h ⟨M / N, by rw [mul_comm, e]⟩
  have := s {⟨0, hN⟩}
  rw [Pr, pow_one, card_singleton, Fintype.card_fin, Fintype.card_fin,
    div_le_div_iff₀ (Nat.cast_pos.2 hM) (Nat.cast_pos.2 hN)] at this
  have c : M / N + 1 ≤ #{c : Fin M | (c : ℕ) % N = 0} := by
    rw [← card_fin (M / N + 1)]
    exact card_le_card_of_injOn (fun i => ⟨i * N, (Nat.mul_le_mul_right N i.is_le).trans_lt lt⟩)
      (fun i _ => by simp) fun i _ j _ e => Fin.ext (Nat.eq_of_mul_eq_mul_right hN (congrArg Fin.val e))
  have d : #{c : Fin M | (c : ℕ) % N = 0} * N ≤ M := by
    simp only [mem_singleton, Fin.mk.injEq, forall_const, Nat.cast_one, one_mul] at this
    exact_mod_cast this
  have := Nat.lt_div_mul_add (a := M) hN
  nlinarith

/-- One coin at a time: a law with weights at most `γ` times uniform multiplies the label by
`γ`; here `γ = (1 + N/2^64)^t`. `Ground` admits such a `γ`. -/
theorem biased_coin {Q Q' Out : Type} [Fintype Q] [Fintype Q'] (φ : Q' → Q) {γ ε : ℝ≥0}
    (h : ∀ c, Pr (fun a => φ a = c) ≤ γ / Fintype.card Q) {next : Q → Proto Out} {good : Out → Prop}
    (r : (Proto.coin ε Q next).RBR good) : (Proto.coin (γ * ε) Q' fun a => next (φ a)).RBR good := by
  obtain ⟨bad, b1, b2⟩ := r
  refine ⟨fun a => bad (φ a), (Pr_count {c | bad c} (fun c a => φ a = c) one_pos fun a ha =>
    card_pos.2 ⟨φ a, by simpa using ha⟩).trans ?_, fun a => b2 _⟩
  rw [Nat.cast_one, div_one]
  refine (sum_le_card_nsmul _ _ _ fun c _ => h c).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left b1 γ.2))
  rw [Pr, nsmul_eq_mul]
  exact (mul_div_assoc _ _ _).symm.trans ((congrArg (· / _) (mul_comm _ _)).trans (mul_div_assoc _ _ _))

/-- The first protocol is the second with coins read through such maps. -/
inductive Biased {Out : Type} : Proto Out → Proto Out → Prop
  | done (o) : Biased (.done o) (.done o)
  | send {M : Type} {n' n} : (∀ m, Biased (n' m) (n m)) → Biased (.send M n') (.send M n)
  | coin {Q Q' : Type} [Fintype Q] [Fintype Q'] (φ : Q' → Q) {γ ε : ℝ≥0} {n' n} :
      (∀ c, Pr (fun a => φ a = c) ≤ γ / Fintype.card Q) → (∀ a, Biased (n' a) (n (φ a))) →
      Biased (.coin (γ * ε) Q' n') (.coin ε Q n)

theorem Biased.rbr {Out : Type} {good : Out → Prop} {π' π : Proto Out} (h : Biased π' π) :
    π.RBR good → π'.RBR good := by
  induction h with
  | done => exact id
  | send _ ih => exact fun r m => ih m (r m)
  | coin φ h _ ih => exact fun r => (biased_coin φ h r).imp fun _ b => ⟨b.1, fun a e => ih a (b.2 a e)⟩

variable {B K F Pos : Type} [Field B] [Field K] [Field F] [Algebra B F] [Algebra K F] [Algebra (ZMod 2) K]
  [Fintype K] [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : PolyMultLevels.Level K F Pos Dom)
  {κ n : ℕ} (e : Fin Λ.w ≃ (Fin κ → Bool) × Fin 3) (θ : Fin 3 → F)

/-- Three rows over `K` make one row over `F`. -/
noncomputable def pack (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) :
    Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H := fun j =>
  ⟨∑ c, C (θ c) * (f (e.symm (j.1, c), j.2) : K[X]).map (algebraMap K F), mem_degreeLT.2 (deg_sum_lt _ fun _ _ =>
    deg_mul_lt (natDegree_C _).le (by rw [degree_map]; exact mem_degreeLT.1 (f _).2) le_rfl)⟩

/-- The claim after the test of the level below and `κ + l` sum rounds. -/
noncomputable def claimOf (o : Out F F[X] 0 (κ + Λ.l)) : Linear F Λ.w Λ.l n :=
  ⟨fun i => θ (e i).2 * ∏ a, if (e i).1 a then o.y (a.castAdd _) else 1 - o.y (a.castAdd _),
    fun a => o.y (a.natAdd κ), o.cl, fun a => o.w (∏ j, bif a j then tower F j else 1)⟩

omit [Fintype K] [Fintype F] [Fintype Pos] in
/-- The linear claim holds of three-word rows exactly when the claim after the sum rounds holds of the packed rows. -/
theorem claimOf_iff (hn : Λ.H ≤ 2 ^ n) (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) (o : Out F F[X] 0 (κ + Λ.l)) :
    (claimOf Λ e θ (n := n) o).claim.err (PolyMultLevels.fold (claimOf Λ e θ (n := n) o).claim.weight fun j => (f j : K[X])) = 0 ↔
      o.w (PolyMultLevels.fold (fun j : (Fin κ → Bool) × (Fin Λ.l → Bool) => ∏ i, if Fin.append j.1 j.2 i then o.y i
        else if true then 1 - o.y i else 1) fun j => (pack Λ e θ f j : F[X])) = o.cl := by
  have e1 : PolyMultLevels.fold (claimOf Λ e θ (n := n) o).claim.weight (fun j => (f j : K[X])) =
      PolyMultLevels.fold (fun j : (Fin κ → Bool) × (Fin Λ.l → Bool) => ∏ i, if Fin.append j.1 j.2 i then o.y i
        else if true then 1 - o.y i else 1) fun j => (pack Λ e θ f j : F[X]) := by
    simp only [PolyMultLevels.fold, pack, Algebra.algebraMap_self, Polynomial.map_id, mul_sum, Fintype.sum_prod_type]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, ← C_mul]
    congr 2
    simp only [Claim.weight, Linear.claim, claimOf, Equiv.apply_symm_apply, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right, ite_true, CharTwo.sub_eq_add, Bool.cond_eq_ite]
    ring
  show o.cl + ∑ a, coef n _ a * o.w _ = 0 ↔ _
  rw [e1]
  set h : F[X] := PolyMultLevels.fold (fun j : (Fin κ → Bool) × (Fin Λ.l → Bool) => ∏ i, if Fin.append j.1 j.2 i then o.y i
        else if true then 1 - o.y i else 1) fun j => (pack Λ e θ f j : F[X])
  have hh : h.degree < (2 ^ n : ℕ) := deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le
    (by rw [degree_map]; exact mem_degreeLT.1 (pack Λ e θ f j).2) hn
  rw [CharTwo.add_eq_zero, eq_comm]
  conv_rhs => rw [(coef_correct hh _).1 rfl]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- **The premise `hc` of `familyLast`, from the tower analysis**: "valid row of the level below" is the relation. -/
theorem hc_of_tower (hn : Λ.H ≤ 2 ^ n) {lv : FoldTowerTests.Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)}
    (hM : Merge M.cf M.m) (read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H → lv.Row)
    {wt : lv.Side → Dual F (Tab (κ + Λ.l) F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed (fun j => Fin.append j.1 j.2) f) = w (read f))
    (p : lv.Hand) :
    (Λ.inClear (.done ()) (fun _ => (p.points 1 M 0 0 fun w cl =>
        Inner.rounds (τ := 0) true (2 / Fintype.card F) w.1 (κ + Λ.l) (wt w) cl).run 0 ![] ![])
      (fun _ o => (claimOf Λ e θ (n := n) o).claim) fun _ f => some (read (pack Λ e θ f))).Knowledge
      fun _ g => p.Valid g := by
  refine fun f => (Proto.rbr_bind _ _).2 ?_
  by_cases hv : p.Valid (read (pack Λ e θ f))
  · exact Proto.rbr_of_forall (fun _ _ => ⟨_, rfl, hv⟩) _
  exact (TowerResults.last_level_tables hs hM true _ read hE p (pack Λ e θ f) hv).mono fun o ho q =>
    (ho ((claimOf_iff Λ e θ hn f o).1 q)).elim

/-- Bad sets give doomed prefixes for the level with refusal. -/
theorem refusing_doomed {O Wit : Type} {π : Unit → Proto O} {cl : Unit → O → Claim F Λ.w Λ.l}
    {ext : Unit → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} {ε₁ εζ εq : ℝ≥0}
    {later : Unit → Λ.View O → Proto Prop} {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit}
    {pr : Projection K Λ.H} {Rel : Unit → Wit → Prop}
    (h : (refusing Λ (.done ()) π cl ext ε₁ εζ εq later A pr).Knowledge Rel) :
    (refusing Λ (.done ()) π cl ext ε₁ εζ εq later A pr).Doomed Rel := fun U => by
  obtain ⟨bad, b1, b2⟩ := h U
  refine .inr (le_trans (Pr_mono fun ans => not_imp_comm.1 fun hb g => ?_) b1)
  refine doomed_bind (((Proto.rbr_bind _ _).1 (b2 ans hb g)).mono fun o ho h => ?_)
  refine (knowledge_iff_doomed_settled (π := .done ()) (st := fun _ => ()) (ε := fun _ => εζ) (rest := fun _ => _)
    (ext := fun _ => ext () fun j =>
    pr.pr (Λ.σ.cmpRat (A.fracs (fun i _ => U i) (agree (s := 1) (fun _ (_ : Unit) => 0) (fun i _ => U i)
      (fun _ => Λ.z ans) fun _ _ => g) (j.1, ())) j.2)) ?_).1 (ho h)
  intro _ ζ g₂ c
  exact (Proto.all_bind _ _).2 (Proto.all_of_forall (fun _ => ⟨rfl, rfl⟩) _)

/-- The last level as the ending of a tower: oracle, seeds, `g`, the test of the level below,
`κ + l` sum rounds, `h`, `ζ`, `g₂`, the points, `m + n` sum rounds. -/
noncomputable def ending (m n : ℕ) {lv : FoldTowerTests.Level B F} (M : Merger F (lv.Eqs 0))
    (read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H → lv.Row)
    (wt : lv.Side → Dual F (Tab (κ + Λ.l) F[X])) (ε₁ εζ εq : ℝ≥0)
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) : Tower lv :=
  .other fun p => refusing Λ (.done ()) (fun _ => (p.points 1 M 0 0 fun w cl =>
      Inner.rounds (τ := 0) true (2 / Fintype.card F) w.1 (κ + Λ.l) (wt w) cl).run 0 ![] ![])
    (fun _ o => (claimOf Λ e θ (n := n) o).claim) (fun _ f => some (read (pack Λ e θ f))) ε₁ εζ εq
    (fun _ q => finalTwoWords q m (claimOf Λ e θ (n := n) q.o)) A pr

/-- **The four last levels of the recursive design meet `Tower.OK`**, so `tower_rbr_sound` takes them. -/
theorem recursive_ends_tower (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) {lv : FoldTowerTests.Level B F}
    (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    (read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H → lv.Row)
    {wt : lv.Side → Dual F (Tab (κ + Λ.l) F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed (fun j => Fin.append j.1 j.2) f) = w (read f))
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) {d m a b c : ℕ}
    (hx : ((Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t), d, m, n, a, b, c) ∈
      [((64, 96, 4, 31, 101, 16), 13, 7, 6, 143, 184, 132 - 16),
       ((64, 48, 4, 31, 112, 14), 14, 6, 6, 167, 184, 132 - 20),
       ((64, 48, 5, 30, 97, 32), 9, 6, 6, 181, 185, 132 - 14),
       ((64, 96, 5, 20, 98, 21), 11, 7, 5, 168, 185, 132 - 16)])
    (hn : #Dom = Λ.t * 2 ^ d) (hm : ∀ q, #(Λ.str q) = 2 ^ d) :
    (ending Λ e θ m n M read wt (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c) A pr).OK := fun p => by
  refine refusing_doomed Λ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with u | u | u | u <;> have x := (Prod.mk.inj u).1 <;> cases (Prod.mk.inj u).2 <;>
    have z := x <;> simp only [Prod.mk.injEq] at z <;> rw [z.2.2.2.2.2] at hn
  · exact recursive_Z Λ A pr hK h3 x hn hm (hc_of_tower Λ e θ (by omega) hs hM read hE p)
  · exact recursive_S Λ A pr hK h3 x hn hm (hc_of_tower Λ e θ (by omega) hs hM read hE p)
  · exact recursive_W Λ A pr hK h3 x hn hm (hc_of_tower Λ e θ (by omega) hs hM read hE p)
  · exact recursive_D Λ A pr hK h3 x hn hm (hc_of_tower Λ e θ (by omega) hs hM read hE p)

instance (n k a ω d₁ d₂ : ℕ) : Decidable (FoldTowerTests.Star n k a ω d₁ d₂) := by unfold FoldTowerTests.Star; infer_instance

/-- The five upper levels of the recursive design meet the premises of `johnson_count`: `n, k, a, ω, d₁, d₂, 𝒥, t`, ground
bits, `𝓛⁺ m`; folds err below `2^-144` and points below `2^-132`. -/
theorem recursive_upper : ∀ x ∈ [(393216, 15872, 79159, 248, 1234, 390538, 979, 48, 21, 48),
    (589824, 7936, 69590, 32, 279, 12052, 223, 36, 21, 36),
    (485376, 245760, 345732, 243, 341, 38064, 197, 237, 16, 275 * 238),
    (93184, 15360, 37932, 166, 409, 46755, 275, 91, 14, 91),
    (258048, 20480, 72812, 313, 1112, 288641, 793, 63, 17, 63)],
    let (n, k, a, ω, d₁, d₂, J, t, g, m) := x
    Star n k a ω d₁ d₂ ∧ k ≤ a ∧ a ≤ n ∧ n * (k - 1) < a ^ 2 ∧ JJ n k a = J ∧
    N0 n k a d₁ d₂ + d₁ * cc n a 0 + 2 * J ≤ 2 ^ (192 - 144) ∧
    ((a - 1) ^ t * 2 ^ 192 + m * n ^ t) * 2 ^ (132 - g) ≤ n ^ t * 2 ^ 192 := by decide +kernel

/-- Such weights exist: `Fin.append` is injective. -/
theorem hE_true {lv : FoldTowerTests.Level B F} (read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H →ₗ[F] lv.Row) :
    ∃ wt : lv.Side → Dual F (Tab (κ + Λ.l) F[X]),
      ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed (fun j => Fin.append j.1 j.2) f) = w (read f) :=
  TowerResults.last_level_weights (Fin.appendEquiv κ Λ.l).injective read
end TowerLevels
