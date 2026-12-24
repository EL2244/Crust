import Vrf.Lattice.Proof.Gaps.Cell
import Vrf.Math.SteadyLaws
import Vrf.Qrom.Plant
/-! # The hash under one key, read in cells, and the search for a cell that fails -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Common.Hop Vrf.Core Vrf.Qrom Function
open scoped ENNReal
variable {P : Params} {rule : Rule} {k : SecretKey P} {T : Bytes → Option P.Stream}

/-- The short points of H under pk lie in the group of their input. Each other point is a group of its own. -/
def loc (P : Params) (pk z : Bytes) : (Input ⊕ Bytes) × Place P :=
  if h : ∃ u : Input × Place P, z = hashIn P pk u.1 u.2.1.1 u.2.1.2 then (.inl h.choose.1, h.choose.2) else (.inr z, place P 0 [])
theorem loc_hash (pk x t) {d : Bytes} (h : d.length ≤ room P) : loc P pk (hashIn P pk x t d) = (.inl x, place P t d) := by
  have e : ∃ u : Input × Place P, hashIn P pk x t d = hashIn P pk u.1 u.2.1.1 u.2.1.2 := ⟨(x, ⟨(t, d), h⟩), rfl⟩
  obtain ⟨-, a, b, c⟩ := (hashIn_inj rfl).1 e.choose_spec
  rw [loc, dif_pos e, ← a]
  exact congrArg _ (Subtype.ext (by rw [place_val h]; exact Prod.ext b.symm c.symm))
theorem loc_inj (pk : Bytes) : Injective (loc P pk) := fun z z' e => by
  unfold loc at e
  split_ifs at e with h h' h'
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    rw [h.choose_spec, h'.choose_spec, Sum.inl_injective a]; exact congrArg (fun u : Place P => hashIn P pk _ u.1.1 u.1.2) b
  · cases congrArg Prod.fst e
  · cases congrArg Prod.fst e
  · exact Sum.inr_injective (congrArg Prod.fst e)

/-- The table that KeyGen leaves: it fixes the key and holds no point of H. -/
structure Keyed (k : SecretKey P) (T : Bytes → Option P.Stream) : Prop where
  new : ∀ x t d, T (hashIn P k.pk x t d) = none
  key : ∀ g : Bytes → P.Stream, (∀ z v, T z = some v → g z = v) → keyAt g k.seed = k
abbrev Cells (P : Params) := Prog (Input ⊕ Bytes) fun _ => Cell P
abbrev spread (k : SecretKey P) (T : Bytes → Option P.Stream) (g : Input ⊕ Bytes → Cell P) : Bytes → P.Stream := Regroup.whole (loc P k.pk) T g
theorem Keyed.hash (h : Keyed k T) (g x t) {d : Bytes} (l : d.length ≤ room P) :
    spread k T g (hashIn P k.pk x t d) = g (.inl x) (place P t d) := by
  rw [spread, Regroup.whole, h.new, loc_hash _ _ _ l]; rfl
theorem Keyed.keyAt (h : Keyed k T) (g) : keyAt (spread k T g) k.seed = k :=
  h.key _ fun z v e => by rw [spread, Regroup.whole, e]; rfl

/-! ## The owner reads the cell alone -/
section
variable {g g' : Bytes → P.Stream} {x : Input}
theorem eval_untilBody {f f' : ℕ → Hashing P (Verdict P)} (h : ∀ a, eval g (f a) = eval g' (f' a)) (l : List ℕ) :
    eval g (untilBody f l) = eval g' (untilBody f' l) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [untilBody, eval_bind, h]; split_ifs <;> simp [ih]
theorem untilBody_none {f : ℕ → Hashing P (Verdict P)} {l : List ℕ} (h : (eval g (untilBody f l)).1 = none) :
    ∀ a ∈ l, ¬ (eval g (f a)).body.isSome := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    simp only [untilBody, eval_bind] at h
    split_ifs at h with c
    · rw [eval_pure] at h; rw [show (eval g (f a)).body = none from h] at c; cases c
    · rw [eval_map] at h; exact List.forall_mem_cons.2 ⟨c, ih h⟩
theorem eval_attempt (rnd b claim a) : eval g (attempt rule k x rnd b claim a) = let s := g (hashIn P k.pk x 3 (coins k rnd a))
    verdict rule k b claim s (g (hashIn P k.pk x 1 ((drawState P s).message k.K k.K7 b claim))) := rfl
theorem eval_prove (rnd) : eval g (prove rule k x rnd) = let b := inputVec P (g (hashIn P k.pk x 0 []))
    (claimOf P (dot P b k.S.k)).elim (none, k.repeats, none, []) fun claim =>
      let r := eval g (untilBody (attempt rule k x rnd b claim) (List.range 4096))
      (r.1.map (· ++ claim), k.repeats, some claim, r.2) := by
  simp only [prove, eval_bind, Lattice.hash, eval_call]
  cases claimOf P _
  · rfl
  · simp only [eval_bind, eval_pure, Option.elim]
theorem fixed_evaluate : fixed g (evaluate P k x) = .pure (eval g (evaluate P k x)) := fixed_eval _ (evaluate_noDraw P x k)
theorem fixed_prove (rnd) : fixed g (prove rule k x rnd) = .pure (eval g (prove rule k x rnd)) := fixed_eval _ (prove_noDraw P x k rnd rule)
variable (h : ∀ t d, d.length ≤ room P → g (hashIn P k.pk x t d) = g' (hashIn P k.pk x t d))
include h
theorem evaluate_congr : eval g (evaluate P k x) = eval g' (evaluate P k x) := by
  simp only [evaluate, out, eval_bind, eval_map, Lattice.hash, eval_call]
  rw [h 0 [] (Nat.zero_le _), h 2 _ (by rw [digits, top_length, room]; omega)]
theorem prove_congr (hP : P.Sized) (rnd) : eval g (prove rule k x rnd) = eval g' (prove rule k x rnd) := by
  simp only [eval_prove, h 0 [] (Nat.zero_le _)]
  rcases e : claimOf P _ with _ | claim
  · simp only [Option.elim_none]
  · simp only [Option.elim_some]
    refine congrArg (fun r : Option Bytes × List (Verdict P) => (r.1.map (· ++ claim), k.repeats, some claim, r.2))
      (eval_untilBody (fun a => ?_) _)
    simp only [eval_attempt]
    rw [h 3 _ (coins_le ..), h 1 _ (message_room _ _ _ _ (claimOf_ok hP.value.2.1 e).2.1)]
end
theorem Keyed.fails (h : Keyed k T) (hP : P.Sized) {g x rnd} (e : (eval (spread k T g) (prove rule k x rnd)).1 = none) :
    Fails rule k (g (.inl x)) := fun claim c => ⟨rnd, fun a ha => by
  rw [Option.mem_def, ← h.hash g x 0 (Nat.zero_le _)] at c
  simp only [eval_prove, c, Option.elim, Option.map_eq_none_iff] at e
  have := untilBody_none e a ha
  simp only [eval_attempt] at this
  rwa [h.hash g x 1 (message_room _ _ _ _ (claimOf_ok hP.value.2.1 c).2.1), h.hash g x 3 (coins_le ..),
    h.hash g x 0 (Nat.zero_le _)] at this⟩
/-- A gap is a cell that fails, as no proof is false. -/
theorem Keyed.gap (h : Keyed k T) (hP : P.Sized) (hC : Correct) (g x rnd) :
    mean (fixed (spread k T g) ((scheme P rule).fails true k.pk (k, k) x rnd)) ind ≤ ind (Fails rule k (g (.inl x))) := by
  have c := hC P rule (spread k T g) k.seed x rnd hP
  rw [fixed_expandSeed_bind, h.keyAt] at c
  simp only [Scheme.fails, Hop.fixed_bind, Hop.fixed_map, fixed_evaluate, fixed_prove,
    PMF.pure_map, PMF.pure_bind] at c ⊢
  rcases e : (eval (spread k T g) (prove rule k x rnd)).1 with _ | p
  · exact (mean_le_one _ ind_le_one).trans (ind_pos (h.fails hP e)).ge
  · rw [e] at c
    exact (congrArg (mean · ind) c).le.trans (by simp)

/-- **The search.** A game that is won only at an input whose cell fails. -/
theorem search {p : Cells P Input} {j q d h : ℕ} (cp : Counted all Sum.isLeft j q d h p) (game : Hashing P Prop)
    (wins : ∀ g, mean (fixed (spread k T g) game) ind ≤ mean (fixed g p) fun x => ind (Fails rule k (g (.inl x)))) :
    mean (lazy (fun _ => unif P.Stream) game T) ind ≤ .ofReal (work (j * q) d (h + 1)) * share rule k := by
  have top : share rule k ≠ ⊤ := mean_ind_ne_top _ _
  have := Qrom.lucky _ _ _ (fun _ => unif (Cell P)) (fun g z => z.isLeft ∧ Fails rule k (g z)) p
    (fun x => Fails rule k <$> call (.inl x)) Sum.isLeft j q d h 1 (share rule k).toReal ENNReal.toReal_nonneg
    ⟨fun _ _ => And.left, fun g z => by
      rw [ENNReal.ofReal_toReal top]; exact mean_ind_mono _ fun v _ e => by simpa using e.2⟩ cp
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g _ x _ r hr e => by
      obtain rfl : r = (Fails rule k (g (.inl x)), [.inl x]) := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨_, List.mem_singleton_self _, rfl, e⟩
  rw [Regroup.lazy_eq (loc P k.pk) T (loc_inj _), mean_ind_true, ← Env.ofReal_pr, ← ENNReal.ofReal_toReal top,
    ← ENNReal.ofReal_mul (p := work _ _ _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (this.trans_eq (by rw [Nat.cast_one])))
  refine ((Math.steady_random _).le (a := 1) (c := 0) fun g => ?_).trans_eq (by rw [zero_add, one_mul])
  rw [zero_add, one_mul, Math.pr_fixed, Math.pr_fixed, Regroup.fixed_read, Hop.fixed_bind, mean_bind]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ ind_le_one)
    ((wins g).trans (mean_mono _ fun x _ => (mean_pure _ _).ge))
end Vrf.Lattice.Gaps
