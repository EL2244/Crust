import NikeParties.Fixed.Secure
import NikeParties.Oracle.Programs

/-!
# Key exchange for `k` parties exists

Protocol 5.4 is efficient and plain. Beside any fixed second oracle, and for almost every table, it is secure against
non-uniform attackers: a union bound over programs turns the bound for one distinguisher into Proposition 7.2.
-/

noncomputable section

namespace NikeParties

open Complexity Filter
open Cryptography (Negligible)

variable {k c : ℕ} [NeZero k] {T : Table}

/-! ## A session looks uniform -/

/-- The strings of a real session have the right lengths. -/
theorem support_realSession_subset (hT : T.IsFull k) (n : ℕ) :
    (realSession k n T).support ⊆ (uniformSession k n).support := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hs
  have length (j) : (T (.g (x j))).length = 3 * n := by
    rw [hT.length_g, mem_support_randomWord.1 (Law.mem_support_pi.1 hx j)]
  refine Law.mem_support_prod.2 ⟨Law.mem_support_pi.2 fun j => mem_support_randomWord.2 (length j), ?_⟩
  rw [mem_support_randomWord, Table.session, hT, width_f (f_mem_points.2 ⟨n, le_rfl, by simpa using length,
    Finset.card_image_le.trans (by simp)⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ 0)), length]
  omega

theorem realSession_upTo (hT : T.IsFull k) {n N : ℕ} (le : n ≤ N) :
    realSession k n (T.upTo k N) = realSession k n T := by
  refine Law.map_congr_support _ fun x hx => ?_
  have short (i) := (mem_support_randomWord.1 (Law.mem_support_pi.1 hx i)).trans_le le
  have pub (i) : T.upTo k N (.g (x i)) = T (.g (x i)) := (hT.answer_upTo N (.pub (x i))).trans (ite_eq_left (short i))
  have key := (hT.answer_upTo N (.key (x 0) (Finset.univ.image fun i => T (.g (x i))))).trans (ite_eq_left (short 0))
  simp only [Table.answer, pub,
    Finset.insert_eq_of_mem (Finset.mem_image_of_mem (fun i => T (.g (x i))) (Finset.mem_univ 0))] at key
  simp only [Table.session, pub, key]

/-- The gap that a program achieves, with the budget `N`, when private keys have `n` bits. -/
def Program.gap (p : Program) (k n : ℕ) (H : Oracle) (N : ℕ) (T : Table) : ℝ :=
  sessionGap k n T fun s => (randomWord N).map fun tape => (p.randomAlg H N s tape).run T.answer

/-- **Proposition 7.2.** For almost every table and all large `N`, no program that fits in `N` bits together with `n`
has an advantage of `2 / N` with the budget `N`, as long as `N ≤ 2 ^ (n / 6)`. -/
theorem ae_abs_gap_lt (k : ℕ) [NeZero k] (H : Oracle) :
    ∀ᵐ T ∂idealTable k, ∀ᶠ N in atTop, ∀ (n : ℕ) (p : Program), codeLength (n, p) ≤ N → N ^ 6 ≤ 2 ^ n →
      |p.gap k n H N (T.upTo k N)| < 2 / N := by
  let bad (N : ℕ) (x : ℕ × Program) (T : Table) := (x.1 ≤ N ∧ N ^ 6 ≤ 2 ^ x.1) ∧ 2 / N ≤ |x.2.gap k x.1 H N T|
  have rare : ∀ᶠ N in atTop, ((randomTable k N).pr fun T => ∃ x, codeLength x ≤ N ∧ bad N x T) ≤ 2 / 2 ^ N := by
    filter_upwards [eventually_ge_atTop (128 * k)] with N large
    refine pr_exists_short_le _ fun x => ?_
    by_cases h : x.1 ≤ N ∧ N ^ 6 ≤ 2 ^ x.1
    · exact (Law.pr_mono _ fun _ => And.right).trans
        (pr_sessionGap_ge (NeZero.pos k) large h.2 h.1 (randomWord N) _ fun _ _ => Program.atMost_alg ..)
    · exact (Law.pr_eq_zero _ fun _ h' => h h'.1).trans_le (by positivity)
  refine (ae_eventually_not rare).mono fun T h => h.mono fun N h n p short few => not_le.1 fun le => ?_
  refine h ⟨(n, p), short, ⟨?_, few⟩, le⟩
  rw [codeLength_pair, codeLength_nat] at short
  omega

/-- Efficient distinguishers cannot tell a session from uniform strings. -/
def LooksUniform (O : Oracle) (k : ℕ) (T : Table) : Prop :=
  ∀ u (D : ℕ → Session k → Law Bool), PPT O u D → Negligible fun n => |sessionGap k n T (D n)|

theorem ae_looksUniform (k : ℕ) [NeZero k] (H : Oracle) : ∀ᵐ T ∂idealTable k, LooksUniform (world T H) k T := by
  filter_upwards [ae_isFull k, ae_abs_gap_lt k H] with T hT secure u D hD
  refine Cryptography.negligible_def.2 fun c => ?_
  have inputs : PPT H u fun n (_ : Unit) => uniformSession k n :=
    (PPT.pi fun _ => .randomWord fun n _ => 3 * n).prod (.randomWord fun n _ => n)
  obtain ⟨program, efficient, same⟩ := hD.exists_programs hT inputs.short
  obtain ⟨N, hN, grows, enough⟩ := exists_budget <| same.and <|
    ((efficient.map fun n _ p => (n, p)).short short_unit).and <|
    (padded_ge PTime.self.pbound).and (padded_ge ((PBound.const 2).mul (PTime.self.pbound.pow c)))
  filter_upwards [grows.eventually secure, eventually_le_two_pow (hN.pbound.pow 6), eventually_gt_atTop 0]
    with n secure few pos
  obtain ⟨same, short, le, large⟩ := enough n
  calc _ = |(program n).gap k n H (N n) (T.upTo k (N n))| := by
        rw [abs_abs, Program.gap, sessionGap, sessionGap, realSession_upTo hT le, Law.bind_congr_support _ same,
          Law.bind_congr_support _ fun s hs => same s (support_realSession_subset hT _ hs)]
    _ ≤ 2 / N n := (secure n _ (short () trivial) few).le
    _ ≤ 2 / (2 * (n : ℝ) ^ c) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast large)
    _ = 1 / (n : ℝ) ^ c := by field_simp

/-! ## The protocol -/

/-- **Protocol 5.4.** A party's state is its private key. Cutting or padding the secret to `n` bits changes nothing
in an honest execution. -/
def baseProtocol (k : ℕ) (T : Table) (n : ℕ) : Protocol k Word where
  setup := .pure []
  gen _ _ := (randomWord n).map fun x => (T.answer (.pub x), x)
  derive i x τ := (T.answer (.key x ((Finset.univ.erase i).image τ.2))).takeD n false

variable {O : Oracle}

omit [NeZero k] in
theorem isEfficient_baseProtocol (h : O.Computes T.answer) (u : Uniformity) :
    Protocol.IsEfficient O u (baseProtocol k T) := by
  have ask : Efficient O u fun _ => T.answer := .of_computes h
  refine ⟨.pure (.of_ptime (.const _)), fun _ => ?_, fun i => ?_⟩
  · exact (PPT.randomWord fun n (_ : Word) => n).bind
      (.pure ((ask.pull (fun _ (p : Word × Word) => .pub p.2) (by ptime)).map fun _ p y => (y, p.2)))
  · exact (ask.pull (fun _ (p : Word × Transcript k) => .key p.1 ((Finset.univ.erase i).image p.2.2))
      (Query.ptime_key (by ptime) (.image (.const _) (by ptime)))).map fun n _ w => w.takeD n false

theorem derive_baseProtocol (hT : T.IsFull k) {n : ℕ} {x : Fin k → Word} (hx : x ∈ ((randomWord n).iid (Fin k)).support)
    (i : Fin k) : (baseProtocol k T n).derive i (x i) ([], fun j => T.answer (.pub (x j))) = (T.session x).2 := by
  have everyone : insert (T (.g (x i))) ((Finset.univ.erase i).image fun j => T (.g (x j))) =
      Finset.univ.image fun j => T (.g (x j)) := by
    rw [← Finset.image_insert (fun j => T (.g (x j))), Finset.insert_erase (Finset.mem_univ i)]
  have secret : (T (.f (Finset.univ.image fun j => T (.g (x j))))).length = n := mem_support_randomWord.1
    (Law.mem_support_prod.1 (support_realSession_subset hT _ (Law.mem_support_map.2 ⟨x, hx, rfl⟩))).2
  simp only [baseProtocol, Table.answer, Table.session, everyone, List.takeD_eq_take false secret.ge,
    List.take_of_length_le secret.le]

theorem execution_baseProtocol (hT : T.IsFull k) (n : ℕ) :
    (baseProtocol k T n).execution = (realSession k n T).map fun s => (([], s.1), fun _ => s.2) := by
  simp only [Protocol.execution, baseProtocol, Law.pure_bind, Law.pi_map, realSession, Law.map_map]
  exact Law.map_congr_support _ fun x hx => congrArg _ (funext (derive_baseProtocol hT hx))

theorem plain_baseProtocol (hT : T.IsFull k) : Plain (baseProtocol k T) := fun n =>
  ⟨rfl, by simp [Protocol.error, execution_baseProtocol hT]⟩

/-- Protocol 5.4 is a key exchange in each of the three models. Proposition 7.2 is applied once to the whole session and
once to the public keys alone. -/
theorem isNIKE_baseProtocol (hT : T.IsFull k) (hO : O.Computes T.answer) (h : LooksUniform O k T) (M : Model) :
    IsNIKE O M (baseProtocol k T) := by
  refine ⟨isEfficient_baseProtocol hO _,
    ⟨fun _ _ _ _ => List.takeD_length .., by simpa only [(plain_baseProtocol hT _).2] using Negligible.zero⟩,
    fun D hD => ?_⟩
  have whole := h _ _ (hD.pull fun _ (s : Session k) => (([], s.1), s.2))
  have publicKeys :=
    h _ _ ((PPT.randomWord fun n _ => n).bind (hD.pull fun _ (p : Session k × Word) => (([], p.1.1), p.2)))
  refine not_not.2 <| (whole.add publicKeys).of_le <| .of_forall fun n => le_of_eq_of_le ?_ (abs_sub _ _)
  simp only [Protocol.advantage, abs_abs, execution_baseProtocol hT, Law.map_bind, sessionGap, uniformSession,
    Law.prod_bind, Law.bind_const, sub_sub_sub_cancel_right]

end NikeParties
