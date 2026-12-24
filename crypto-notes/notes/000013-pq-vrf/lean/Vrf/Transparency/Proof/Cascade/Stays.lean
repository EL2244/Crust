import Vrf.Transparency.Statement.Cascade
import Vrf.Transparency.Proof.Histories.Agreement
import Vrf.Core.Proof.Tables
import Vrf.Math.Tables
/-! # The cascade keeps presence and absence -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Common Vrf.Core Merkle Vrf.Math
open scoped ENNReal
variable {Q D N : Type} {R : Q → Type} {S : Verifier Q R} {H : Point S → S.In} {T : Tree (List S.PK) S.In D N}

theorem walk_append (u : S.In) (l m : List (S.PK × S.Out × S.Proof)) :
    walk H u (l ++ m) = ((walk H u l).1 ++ (walk H (walk H u l).2 m).1, (walk H (walk H u l).2 m).2) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, walk, ih]
/-- One key and input have one value among the claims. -/
def Single (l l' : List (Point S × S.Proof)) : Prop := ∀ c ∈ l, ∀ c' ∈ l', c.1.1 = c'.1.1 → c.1.2.1 = c'.1.2.1 → c.1.2.2 = c'.1.2.2
theorem same_end {u : S.In} {l l' : List (S.PK × S.Out × S.Proof)} (p : l.map (·.1) <+: l'.map (·.1))
    (s : Single (walk H u l).1 (walk H u l').1) : (walk H u l).2 = (walk H u (l'.take l.length)).2 := by
  induction l generalizing u l' with
  | nil => rfl
  | cons a l ih =>
    cases l' with
    | nil => simp at p
    | cons b l' =>
      obtain ⟨e : a.1 = b.1, p⟩ := List.cons_prefix_cons.1 p
      have v : a.2.1 = b.2.1 := s _ (.head _) _ (.head _) e rfl
      simp only [walk, List.length_cons, List.take_succ_cons] at s ⊢
      rw [e, v] at s ⊢
      exact ih p fun c m c' m' => s c (.tail _ m) c' (.tail _ m')

variable {o : Run S D N} {v : D}
variable (H o v) in
/-- The tree of epoch `i` holds `v` at the label that the later lookup passes in that generation. -/
def At (i : ℕ) : Prop := find (o.leaves i) (walk H o.x (o.a'.1.take (o.keys i).length)).2 = some v
variable (au : o.Audited H) (one : Single (o.claims H) (o.claims H)) (inj : ∀ c ∈ o.claims H, ∀ c' ∈ o.claims H, H c.1 = H c'.1 → c.1 = c'.1)
  (top : o.a'.1.map (·.1) = o.keys o.e')
include au in
theorem keys_prefix {i j : ℕ} (le : i ≤ j) (le' : j ≤ o.e') : o.keys i <+: o.keys j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rcases h : o.rows j with _ | r
    · rw [(au.grows j le' h).1]
    · rw [(au.rotates j le' r h).1]; exact List.prefix_append ..
include au one inj top
theorem rotate {i : ℕ} (lt : i < o.e') (h : o.rows i ≠ none) : At H o v i ↔ At H o v (i + 1) := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨k, s⟩ := au.rotates i lt r hr
  obtain ⟨rest, e⟩ := keys_prefix au (Nat.succ_le_of_lt lt) le_rfl
  rw [← top, k, List.append_assoc, eq_comm, List.map_eq_append_iff] at e
  obtain ⟨l, l', e, e₁, e₂⟩ := e
  obtain ⟨a, l', rfl, ea, -⟩ := List.map_eq_cons_iff.1 e₂
  have n : (o.keys i).length = l.length := by rw [← e₁, List.length_map]
  have t₁ : o.a'.1.take (o.keys i).length = l := by rw [e, n, List.take_left]
  have t₂ : o.a'.1.take (o.keys (i + 1)).length = l ++ [a] := by
    rw [k, e, List.length_append, n, List.append_cons]; exact List.take_left' (by simp)
  have m : ((a.1, (walk H o.x l).2, a.2.1), a.2.2) ∈ o.claims H := by
    simp only [Run.claims, e, walk_append, walk, List.mem_append, List.mem_cons, true_or, or_true]
  have row (c) (hc : c ∈ r.2) : ((r.1, c.1, c.2.1), c.2.2) ∈ o.claims H :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, by simp only [hr, Option.toList_some, List.flatMap_singleton]; exact List.mem_map_of_mem hc⟩)
  simp only [At, t₁, t₂, walk_append, walk, ea]
  constructor <;> intro f
  · obtain ⟨_, mr, q⟩ := List.mem_map.1 ((s.old_list _).1 (by rw [f]; simp))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mr
    have := s.leaves _ mr
    rwa [show c.2.1 = a.2.1 from one _ (row c hc) _ m ea.symm q, show c.1 = _ from q, f] at this
  · obtain ⟨_, mr, q⟩ := List.mem_map.1 ((s.new_list _).1 (by rw [f]; simp))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mr
    have z := inj _ (row c hc) _ m (ea ▸ q)
    rw [← show c.1 = (walk H o.x l).2 from congrArg (·.2.1) z, ← s.leaves _ mr, q, f]
theorem forward {i j : ℕ} (le : i ≤ j) (le' : j ≤ o.e') (h : At H o v i) : At H o v j := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases q : o.rows j = none
    · obtain ⟨e, s⟩ := au.grows j le' q
      rw [At, e]; exact Agreement.find_mono (au.distinct _ le') s (ih (by omega))
    · exact (rotate au one inj top le' q).1 (ih (by omega))
theorem backward {i j : ℕ} (le : i ≤ j) (le' : j ≤ o.e') (all : ∀ t, i ≤ t → t < j → o.rows t ≠ none) (h : At H o v j) : At H o v i := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j le ih => exact ih (by omega) (fun t a b => all t a (by omega)) ((rotate au one inj top le' (all j le (by omega))).2 h)
omit au inj top in
theorem agrees (ap : T.Apart) (p : o.Passes H T) (nb : ∀ b ∈ o.suspects H T, ¬ Holds H T b) : o.Agrees := by
  obtain ⟨au, le, a, a'⟩ := p
  simp only [Run.suspects, List.forall_mem_append, List.map_append, List.forall_mem_map] at nb
  have inj c (m : c ∈ o.claims H) c' (m' : c' ∈ o.claims H) (e : H c.1 = H c'.1) : c.1 = c'.1 :=
    by_contra fun n => nb.1 (c, c') (List.pair_mem_product.2 ⟨m, m'⟩) ⟨n, e⟩
  obtain ⟨k, f⟩ := binds_proof _ _ _ _ T _ _ _ _ _ _ ap (au.distinct _ le) ⟨_, .head _, a.2, rfl, rfl⟩ nb.2.1
  obtain ⟨k', f'⟩ := binds_proof _ _ _ _ T _ _ _ _ _ _ ap (au.distinct _ le_rfl) ⟨_, .head _, a'.2, rfl, rfl⟩ nb.2.2
  have s v : o.a.2.leaf = some v ↔ At H o v o.e := by
    rw [f, a.1, At, ← k, List.length_map, same_end (k ▸ k' ▸ keys_prefix au le le_rfl) fun c m c' m' =>
      one c (by simp [Run.claims, m]) c' (by simp [Run.claims, m'])]
  have s' v : o.a'.2.leaf = some v ↔ At H o v o.e' := by rw [f', a'.1, At, ← k', List.length_map, List.take_length]
  have fw v (h : o.a.2.leaf = some v) := (s' v).2 (forward au one inj k' le le_rfl ((s v).1 h))
  exact ⟨fw, fun all => Option.ext fun v => ⟨fw v, fun h => (s v).2 (backward au one inj k' le le_rfl all ((s' v).1 h))⟩⟩
omit au one inj top

/-! ## On fixed oracles, checks pass independently -/
variable {ι : Type} (g : (x : Q) → R x) (f : ι → Prog Q R Prop)
def pass (p : Prog Q R Prop) : ℝ≥0∞ := mean (fixed g p) fun u => ind (¬ u)
theorem pass_le (p : Prog Q R Prop) : pass g p ≤ 1 := mean_ind_le_one _ _
theorem pass_cons (a : ι) (l : List ι) : pass g (anyOf (a :: l) f) = pass g (f a) * pass g (anyOf l f) := by
  change mean (fixed g (f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w))) _ = _
  simp only [fixed_seq, fixed_pure, mean_bind, mean_pure, not_or, ind_and, mean_mul, mean_mul_const, pass]
theorem pass_one {a : ι} {l : List ι} (m : a ∈ l) : pass g (anyOf l f) ≤ pass g (f a) := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [pass_cons]
    rcases List.mem_cons.1 m with rfl | m
    exacts [mul_le_of_le_one_right' (pass_le ..), (mul_le_of_le_one_left' (pass_le ..)).trans (ih m)]
theorem pass_two {a b : ι} {l : List ι} (m : a ∈ l) (m' : b ∈ l) (n : a ≠ b) : pass g (anyOf l f) ≤ pass g (f a) * pass g (f b) := by
  induction l with
  | nil => cases m
  | cons c l ih =>
    rw [pass_cons]
    rcases List.mem_cons.1 m with rfl | h
    · exact mul_le_mul_right (pass_one g f ((List.mem_cons.1 m').resolve_left n.symm)) _
    · rcases List.mem_cons.1 m' with rfl | h'
      · rw [mul_comm]; exact mul_le_mul_left (pass_one g f h) _
      · exact (mul_le_of_le_one_left' (pass_le ..)).trans (ih h h')

theorem stays_proof : Stays := by
  intro Q D N R S H T E B c₀
  refine ⟨fun ap hE => ?_, fun o k h => ⟨Law.calls_map.2 h, Law.calls_map.2 h⟩⟩
  refine (Core.Proof.pr_le_sum hE _ (fun b : Bool => cond b _ _) fun g => ?_).trans (Fintype.sum_bool _).le
  simp only [Fintype.sum_bool, cond, twoProofs, finder, ← mean_ind_true, fixed_seq, fixed_map, fixed_pure, mean_bind, mean_map,
    mean_pure, ← mean_add]
  refine mean_mono _ fun o _ => ?_
  by_cases q : ∃ b ∈ o.suspects H T, Holds H T b
  · rw [ind_pos (List.find?_isSome.2 (by simpa using q))]
    exact (mean_ind_le_one _ _).trans le_add_self
  refine le_trans ?_ le_self_add
  simp only [not_exists, not_and] at q
  generalize hc : List.find? _ (o.claims H ×ˢ o.claims H) = c
  rcases c with _ | c
  · refine (mean_le _ fun _ _ => (ind_neg fun w => w.2.2 (agrees (fun c m c' m' a b => by_contra fun n => ?_) ap w.2.1 q)).le).trans zero_le
    simpa [a, b, n] using List.find?_eq_none.1 hc (c, c') (List.pair_mem_product.2 ⟨m, m'⟩)
  obtain ⟨m, m'⟩ := List.pair_mem_product.1 (List.mem_of_find?_eq_some hc)
  have hc := List.find?_some hc
  obtain ⟨a, b, n⟩ := of_decide_eq_true hc
  refine (mean_mono _ fun _ _ => ind_mono And.left).trans ((pass_two g _ m m' fun e => n (e ▸ rfl)).trans ?_)
  simp only [pass, fixed_map, mean_map, Option.elim, ← a, ← b, ← mean_mul_const, ← mean_mul, ← ind_and]
  rw [mean_comm]
  refine mean_mono _ fun y _ => mean_mono _ fun y' _ => ind_mono fun ⟨h, h'⟩ => ?_
  rw [not_not.1 h, not_not.1 h']; simpa using n
end Vrf.Transparency.Cascade
