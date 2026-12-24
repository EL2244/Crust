import SignatureFloors.LevelInstances
import SignatureFloors.TableScheme
import RedrawFloors.ChainInstance
/-! With one of the listed hypotheses left out, the bounds at polynomial cost and the binomial bound become false; broken schemes have no level. -/
open scoped Classical
open Real
noncomputable section
namespace PlainSigFloors.Broken

/-- The hypotheses that can be left out. For signatures, one signature takes the place of 2^(ε lam). -/
inductive Hyp | keys | signatures | messages | complete | level
  deriving DecidableEq

/-- PolyRange, completeness α and the level, without the hypothesis k. -/
structure Premises (k : Option Hyp) (d : ℕ) (ε lam : ℝ) (Q0 q qs : ℕ) (M : Type) [Fintype M] (α : ℝ) (level : Prop) : Prop where
  keys : k ≠ some .keys → Q0 ≤ lam ^ d
  cost : q ≤ lam ^ d
  signatures : (if k = some .signatures then 1 else (2 : ℝ) ^ (ε * lam)) ≤ qs
  messages : k ≠ some .messages → (2 : ℝ) ^ lam ≤ Fintype.card M
  complete : k ≠ some .complete → 1 / 2 ≤ α
  level : k ≠ some .level → level

def QueriesBut (k : Option Hyp) : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (Q0 q v qs : ℕ) (lam : ℝ),
    lam0 ≤ lam → sc.Joint Q0 q v → Premises k d ε lam Q0 q qs M sc.alpha (HasLevel sc.euf lam qs) →
    c * lam ^ 2 / logb 2 lam ^ 2 ≤ v

def LengthBut (k : Option Hyp) : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q qs l : ℕ) (lam : ℝ),
    lam0 ≤ lam → sc.Joint Q0 q q → Premises k d ε lam Q0 q qs M sc.alpha (HasLevel sc.euf lam qs) → sc.DetQuery →
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
    c * lam ^ 3 / logb 2 lam ^ 2 ≤ l

theorem premises_none {d ε lam Q0 q qs M} [Fintype M] {α level} :
    Premises none d ε lam Q0 q qs M α level ↔ PolyRange d ε lam Q0 q qs M ∧ 1 / 2 ≤ α ∧ level :=
  ⟨fun h => ⟨⟨h.keys nofun, h.cost, h.signatures, h.messages nofun⟩, h.complete nofun, h.level nofun⟩,
    fun ⟨⟨a, b, c, d⟩, e, f⟩ => ⟨fun _ => a, b, c, fun _ => d, fun _ => e, fun _ => f⟩⟩

/-- With nothing left out, these are the statements of polyQueries and polyLength. -/
theorem but_none : (QueriesBut none ↔ PolyQueries) ∧ (LengthBut none ↔ PolyLength) := by
  unfold QueriesBut LengthBut PolyQueries PolyLength
  simp only [premises_none, and_imp]
  constructor <;> refine forall₃_congr fun _ _ _ => exists₂_congr fun _ _ => and_congr_right fun _ => ?_
  · exact ⟨fun h X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc Q0 q v qs lam a b c => h X Y M R0 R C SK PK S sc Q0 q v qs lam a c b,
      fun h X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc Q0 q v qs lam a b c => h X Y M R0 R C SK PK S sc Q0 q v qs lam a c b⟩
  · exact ⟨fun h X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q qs l lam a b c => h X Y M R0 R SK PK S sc S0 Q0 q qs l lam a c b,
      fun h X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q qs l lam a b c => h X Y M R0 R SK PK S sc S0 Q0 q qs l lam a c b⟩

/-- At level n, a scheme that meets all but k with at most n verifier queries and 4 n² bits. -/
def Cheap (k : Hyp) (n : ℕ) : Prop :=
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M) (_ : Fintype R0) (_ : Fintype R)
    (_ : Fintype S) (sc : Scheme X Y M R0 R SK PK S) (Q0 q v qs : ℕ),
    sc.Joint Q0 q v ∧ Premises (some k) 2 1 n Q0 q qs M sc.alpha (HasLevel sc.euf n qs) ∧ sc.DetQuery ∧ v ≤ n ∧ Fintype.card S ≤ 2 ^ (4 * n ^ 2)

theorem hasLevel {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
    {sc : Scheme X Y M R0 R SK PK S} {lam : ℝ} {qs : ℕ} (h : sc.Level lam qs) : HasLevel sc.euf lam qs := fun B T hT hB => by
  rw [← sc.adv_early, div_eq_mul_inv, ← rpow_neg (by norm_num)]
  exact h _ T hT fun k => ((B k).early_ok _ _ _ (hB k) le_rfl).2

/-- The verifier reads nothing and answers b. -/
def const (b : Bool) (M : Type) : Scheme Unit Unit M Unit Unit Unit Unit Unit :=
  ⟨fun _ => .unif _, .unif _, .unif _, fun _ => .ret ((), ()), fun _ _ _ => .ret (), fun _ _ _ => .ret b⟩
theorem const_bounds (b M) [Fintype M] [Nonempty M] : (const b M).Bounds 0 0 0 := ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem refuse_forges {M} [Fintype M] [Nonempty M] (f) (B : Forger Unit Unit M Unit) : ∀ ms, (const false M).forges () () f B ms = 0 := by
  induction B with
  | giveup => intro; rfl
  | out => intro; simp [Scheme.forges, const, Q.run, ind]
  | query _ _ ih => exact fun _ => ih _ _
  | sign _ _ ih => intro; simp [Scheme.forges, ih]
  | coin _ _ _ ih => intro; simp [Scheme.forges, ih]
theorem refuse_euf {M} [Fintype M] [Nonempty M] (B) : (const false M).euf B = 0 := by
  exact (congrArg _ (funext fun _ => (congrArg _ (funext fun f => refuse_forges f _ _)).trans (Law.E_const _ 0))).trans (Law.E_const _ 0)
theorem accept_alpha {M} [Fintype M] [Nonempty M] : (const true M).alpha = 1 := by
  simp [Scheme.alpha, Scheme.EW, Scheme.Acc, Scheme.verT, const, Q.run, ind]

/-- One secret for each of at most 2^n messages, of 3 n + 3 bits, gives level n. -/
theorem table (n qs : ℕ) (M : Type) [Fintype M] [Nonempty M] (h : Fintype.card M ≤ 2 ^ n) :
    (tb (Fin (2 ^ (3 * n + 3))) (Fin (2 ^ (3 * n + 3))) M).Level n qs := fun A T hT hA => (tb_sound A _ _ hA).trans (by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have c : (Fintype.card M : ℝ) ≤ 2 ^ n := by exact_mod_cast h
  have u1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [Fintype.card_fin, rpow_neg (by norm_num), rpow_natCast]
  push_cast
  rw [show (2 : ℝ) ^ (3 * n + 3) = 8 * (2 ^ n * (2 ^ n * 2 ^ n)) by ring]
  generalize (2 : ℝ) ^ n = u at *
  calc _ ≤ u * (((T : ℝ) * u + T * u + T * u) * (1 / (8 * (u * (u * u))) + 1 / (8 * (u * (u * u))))) := by
        gcongr <;> nlinarith
    _ = 3 / 4 * ((T : ℝ) * u⁻¹) := by field_simp; ring
    _ ≤ _ := by have : 0 ≤ (T : ℝ) * u⁻¹ := by positivity
                linarith)

theorem cheap (k : Hyp) (n : ℕ) (hn : 4 ^ 13 ≤ n) : Cheap k n := by
  have p1 : (2 : ℝ) ^ (1 * (n : ℝ)) ≤ (2 ^ n : ℕ) := by rw [one_mul, rpow_natCast]; push_cast; rfl
  have p2 : (2 : ℝ) ^ (n : ℝ) ≤ Fintype.card (Fin (2 ^ n)) := by simpa using p1
  have n1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have tab : ∀ (k : Hyp) (M : Type) [Fintype M] [Nonempty M], k ≠ .signatures → Fintype.card M ≤ 2 ^ n →
      (some k ≠ some .keys → (Fintype.card M : ℝ) ≤ n ^ 2) → (some k ≠ some .messages → (2 : ℝ) ^ (n : ℝ) ≤ Fintype.card M) → Cheap k n :=
    fun k M _ _ s a b c => ⟨_, _, M, _, _, _, _, _, _, _, _, _, _, _, inferInstance, tb (Fin (2 ^ (3 * n + 3))) (Fin (2 ^ (3 * n + 3))) M, _, 1, 1, 2 ^ n,
      tb_bounds.joint le_rfl le_rfl le_rfl, ⟨b, by simpa using n1, by rwa [if_neg (by simpa using s)], c, fun _ => by rw [tb_alpha]; norm_num,
        fun _ => hasLevel (table n _ _ a)⟩, fun _ _ _ _ _ => rfl, by omega, by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (by nlinarith)⟩
  cases k with
  | keys => exact tab _ (Fin (2 ^ n)) nofun (by simp) (fun h => absurd rfl h) fun _ => p2
  | messages => exact tab _ Unit nofun (by simpa using Nat.one_le_two_pow) (fun _ => by simpa using n1) fun h => absurd rfl h
  | complete => exact ⟨_, _, Fin (2 ^ n), _, _, _, _, _, _, _, _, inferInstance, _, _, inferInstance, const false _, 0, 0, 0, 2 ^ n,
      (const_bounds _ _).joint le_rfl le_rfl le_rfl, ⟨fun _ => by simp, by simp, p1, fun _ => p2, fun h => absurd rfl h,
        fun _ B T _ _ => by rw [refuse_euf]; positivity⟩, fun _ _ _ _ _ => rfl, by omega, by simpa using Nat.one_le_two_pow⟩
  | level => exact ⟨_, _, Fin (2 ^ n), _, _, _, _, _, _, _, _, inferInstance, _, _, inferInstance, const true _, 0, 0, 0, 2 ^ n,
      (const_bounds _ _).joint le_rfl le_rfl le_rfl, ⟨fun _ => by simp, by simp, p1, fun _ => p2, fun _ => by rw [accept_alpha]; norm_num,
        fun h => absurd rfl h⟩, fun _ _ _ _ _ => rfl, by omega, by simpa using Nat.one_le_two_pow⟩
  | signatures =>
    obtain ⟨⟨enc, lst, hA, hD, hl⟩, H⟩ := Chain.slot_instance.1 n hn
    obtain ⟨⟨Q0, qS, v, m⟩, lv, -, dq, sz⟩ := H enc lst hA hD hl (n ^ 2) 2 (Fin (2 ^ (2 * n))) le_rfl le_rfl (by simp)
    have := Chain.word_nontrivial (b := n + 2 * Chain.tOf n + 4) (by omega)
    have b := ((Chain.slot_forge_bound _ _ _ _ (Fin (2 ^ (2 * n))) id enc (Chain.k1 n) (Chain.k1 n)
      (fun d => by convert Tree.unif_eq d; rfl) hA (fun x => (hD x).le) (by simp)).2 _ lst hl).1
    have p := Chain.par hn
    have := p.t1; have := p.ts; have := p.n1; have := p.n2
    have tn : 600 * Chain.tOf n ≤ n := by nlinarith
    have j := m.bounds.joint m.gen m.run le_rfl
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, inferInstance, _, _, inferInstance, _, n ^ 2, n ^ 2, Chain.k1 n + 2, 1,
      ⟨j.gen, j.run, (b.joint le_rfl le_rfl le_rfl).ver⟩, ⟨fun _ => by simp, by simp, by simp, fun _ => le_trans ?_ m.msgs,
        fun _ => by rw [m.complete]; norm_num, fun _ => hasLevel (lv 1 le_rfl).2.2⟩, dq, by rw [Chain.k1]; omega, ?_⟩
    · exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · refine ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans sz).trans (Nat.pow_le_pow_right two_pos ?_)
      exact (Nat.pow_le_pow_left (by omega : _ ≤ 2 * n) 2).trans_eq (by ring)

theorem large (c lam0 : ℝ) (c0 : 0 < c) : ∃ n : ℕ, 4 ^ 13 ≤ n ∧ lam0 ≤ n ∧ 0 < logb 2 n ^ 2 ∧ logb 2 n ^ 2 < c * n := by
  have h := ((isLittleO_pow_logb_id_atTop (b := 2) (n := 2)).bound (half_pos c0)).and (Filter.eventually_ge_atTop (max lam0 (4 ^ 13)))
  obtain ⟨n, a, b⟩ := (tendsto_natCast_atTop_atTop.eventually h).exists
  have b' : (4 : ℝ) ^ 13 ≤ n := (le_max_right _ _).trans b
  have l : 0 < logb 2 (n : ℝ) := logb_pos (by norm_num) (by linarith)
  rw [norm_of_nonneg (by positivity), id, norm_of_nonneg (by positivity)] at a
  exact ⟨n, by exact_mod_cast b', (le_max_left _ _).trans b, by positivity, by nlinarith⟩

/-- Each hypothesis of polyQueries that Hyp lists is needed. -/
theorem queries_needs (k : Hyp) : ¬ QueriesBut (some k) := fun H => by
  obtain ⟨c, l0, c0, H⟩ := H 2 1 one_pos
  obtain ⟨n, a, b, L, d⟩ := large c l0 c0
  obtain ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, _, sc, Q0, q, v, qs, j, p, -, vn, -⟩ := cheap k n a
  have := H X Y M R0 R Unit SK PK S ⟨sc.μ, sc.coin0, sc.coin, Law.unif Unit, sc.Gen, sc.Sign, fun k m s _ => sc.Ver k m s⟩ Q0 q v qs n b (fun _ => j)
    {p with
      complete := fun h => (p.complete h).trans_eq (Law.E_const _ sc.alpha).symm
      level := fun h B T hT hB => (Law.E_const _ (sc.euf B)).trans_le (p.level h B T hT hB)}
  have vn : (v : ℝ) ≤ n := by exact_mod_cast vn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ L] at this
  nlinarith [mul_le_mul_of_nonneg_right vn L.le, mul_lt_mul_of_pos_left d n0]

/-- Each of these hypotheses of polyLength is needed. -/
theorem length_needs (k : Hyp) : ¬ LengthBut (some k) := fun H => by
  obtain ⟨c, l0, c0, H⟩ := H 2 1 one_pos
  obtain ⟨n, a, b, L, d⟩ := large (c / 4) l0 (by positivity)
  obtain ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, _, sc, Q0, q, v, qs, j, p, dq, -, sz⟩ := cheap k n a
  have := H X Y M R0 R SK PK S sc Finset.univ Q0 q qs (4 * n ^ 2) n b (j.mono _ le_rfl (min_le_right _ _)) p dq (fun _ _ _ _ => Finset.mem_univ _)
    (sz.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ L] at this
  push_cast at this
  nlinarith [mul_lt_mul_of_pos_left d (mul_pos n0 n0)]

/-- BinomialFloorAt, without the hypothesis k. -/
def BinomialBut (k : Option Hyp) (φ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 v q : ℕ) (δ μ : ℝ),
    sc.Joint Q0 q v → (k ≠ some .keys → Q0 = q) → 1 ≤ v → 2 * v ≤ q → φ v ≤ v → (k ≠ some .complete → sc.alpha = 1) →
    0 < δ → δ ≤ 1 → 0 < μ → μ ≤ 1 →
    (k ≠ some .messages → c * q ^ 2 * q.choose (φ v) / (μ * δ ^ 2) ≤ Fintype.card M) →
    ∃ (T : ℕ) (A : PK → Early X Y M S), T ≤ c * q ^ 2 * q.choose (φ v) / (μ * δ ^ 2) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls T T) ∧ 1 - (δ + μ) < sc.adv A

theorem binomial_none {φ c} : BinomialBut none φ c ↔ BinomialFloorAt φ c :=
  ⟨fun h X Y M R0 R SK PK S _ _ _ _ _ _ sc v q δ μ a b d e f g i j l m =>
      h X Y M R0 R SK PK S sc q v q δ μ a (fun _ => rfl) b d e (fun _ => f) g i j l fun _ => m,
    fun h X Y M R0 R SK PK S _ _ _ _ _ _ sc _ v q δ μ a o b d e f g i j l m =>
      h X Y M R0 R SK PK S sc v q δ μ (o nofun ▸ a) b d e (f nofun) g i j l (m nofun)⟩

/-- The binomial bound needs its hypotheses on key generation, messages and completeness, for every φ and c, once φ v ≤ v somewhere. -/
theorem binomial_needs (k : Hyp) (hk : k = .keys ∨ k = .messages ∨ k = .complete) {φ : ℕ → ℕ} {c v : ℕ} (v1 : 1 ≤ v) (hv : φ v ≤ v) :
    ¬ BinomialBut (some k) φ c := fun H => by
  obtain ⟨B, hB⟩ := exists_nat_ge (c * ((2 * v : ℕ) : ℝ) ^ 2 * (2 * v).choose (φ v) / (1 / 4 * (1 / 4) ^ 2))
  have big : _ ≤ (Fintype.card (Fin (B + 1)) : ℝ) := hB.trans (by simp)
  have tab : ∀ (M : Type) [Fintype M] [Nonempty M] (Q0 : ℕ), Fintype.card M ≤ Q0 → (some k ≠ some .keys → Q0 = 2 * v) →
      (some k ≠ some .messages → c * ((2 * v : ℕ) : ℝ) ^ 2 * (2 * v).choose (φ v) / (1 / 4 * (1 / 4) ^ 2) ≤ Fintype.card M) → False := fun M _ _ Q0 a b d => by
    obtain ⟨N, hN⟩ : ∃ N, N = 4 * Fintype.card M * (B + Fintype.card M + 1) := ⟨_, rfl⟩
    obtain ⟨T, A, t, p, w⟩ := H _ _ M _ _ _ _ _ (tb (Fin (N + 1)) (Fin (N + 1)) M) Q0 v (2 * v) (1 / 4) (1 / 4) (tb_bounds.joint a (by omega) v1) b v1 le_rfl hv
      (fun _ => tb_alpha) (by norm_num) (by norm_num) (by norm_num) (by norm_num) d
    have s := w.trans_le (tb_sound A T T fun k => (p k).2)
    have t := mul_le_mul_of_nonneg_left (t.trans hB) (Nat.cast_nonneg (α := ℝ) (Fintype.card M))
    rw [Fintype.card_fin, ← add_div (1 : ℝ) 1 ((N + 1 : ℕ) : ℝ), ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ (by positivity), hN] at s
    push_cast at s
    linarith
  rcases hk with rfl | rfl | rfl
  · exact tab (Fin (B + 1)) _ le_rfl (fun h => absurd rfl h) fun _ => big
  · exact tab Unit (2 * v) (by simp; omega) (fun _ => rfl) fun h => absurd rfl h
  · obtain ⟨T, A, -, p, w⟩ := H _ _ (Fin (B + 1)) _ _ _ _ _ (const false _) (2 * v) v (2 * v) (1 / 4) (1 / 4)
      ((const_bounds _ _).joint (by omega) (by omega) (by omega)) (fun _ => rfl) v1 le_rfl hv (fun h => absurd rfl h)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun _ => big
    rw [← Scheme.euf_forger _ fun k => (p k).1, refuse_euf] at w
    norm_num at w

/-- So does the statement of binomial_floor_joint. -/
theorem part_a_needs (k : Hyp) (hk : k = .keys ∨ k = .messages ∨ k = .complete) : ¬ ∃ a c : ℕ, BinomialBut (some k) (fun v => ⌈a * √v⌉₊) c :=
  fun ⟨a, _, H⟩ => binomial_needs k hk (φ := fun v => ⌈a * √v⌉₊) (v := (a + 1) ^ 2) (Nat.one_le_pow _ _ a.succ_pos) (Nat.ceil_le.2 (by
    push_cast; rw [sqrt_sq (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) a])) H

section
variable {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S)
/-- In the game as written out, a scheme has no level above 0 if a signature on m always verifies for another message. -/
theorem replay_loses (m m' : M) (hm : m' ≠ m) (h : ∀ r0 f r, (sc.Ver (sc.pk r0 f) m' ((sc.Sign (sc.sk r0 f) m r).run f)).run f = true)
    (lam : ℝ) (hl : 0 < lam) : ¬ HasLevel sc.euf lam 1 := fun H => by
  have a := H (fun _ => .sign m fun s => .out m' s) 1 le_rfl fun _ => ⟨le_rfl, le_rfl, fun _ => trivial⟩
  simp [Scheme.euf, Scheme.EW, Scheme.forges, ind, h, hm] at a
  exact a.not_gt (inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) hl))
/-- Nor if the public key fixes a signature that always verifies. -/
theorem public_loses (m : M) (s : PK → S) (h : ∀ r0 f, (sc.Ver (sc.pk r0 f) m (s (sc.pk r0 f))).run f = true)
    (lam : ℝ) (hl : 0 < lam) (qs : ℕ) : ¬ HasLevel sc.euf lam qs := fun H => by
  have a := H (fun k => .out m (s k)) 1 le_rfl fun _ => trivial
  simp [Scheme.euf, Scheme.EW, Scheme.forges, ind, h] at a
  exact a.not_gt (inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) hl))
/-- Handing back a signature that the signer gave is no forgery. -/
theorem signed_wins_nothing (m : M) : sc.euf (fun _ => .sign m fun s => .out m s) = 0 := by
  simp [Scheme.euf, Scheme.EW, Scheme.forges, ind]
end
end PlainSigFloors.Broken
#print axioms PlainSigFloors.Broken.but_none
#print axioms PlainSigFloors.Broken.queries_needs
#print axioms PlainSigFloors.Broken.length_needs
#print axioms PlainSigFloors.Broken.binomial_none
#print axioms PlainSigFloors.Broken.binomial_needs
#print axioms PlainSigFloors.Broken.part_a_needs
#print axioms PlainSigFloors.Broken.replay_loses
#print axioms PlainSigFloors.Broken.public_loses
#print axioms PlainSigFloors.Broken.signed_wins_nothing
