import Vrf.Hash.Audit.Proof.Deadline
import Vrf.Hash.Audit.Statement.Timed
import Vrf.Hash.Bias.Proof.Tables
/-! Secrets that a table opens, on an oracle that answers all outputs under one key at one point. -/
noncomputable section
namespace Vrf.Hash.Audit.Timed
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {Z V Y Acc B S In N Msg : Type} {h : ℕ} {join : N × N ↪ In}

section Walk
variable {τ τ' : Addr → In → Option N} {r : N}
variable (join h τ r) in
/-- The table leads from the root down to the input x of leaf c. -/
def Reach (c : ℕ) (x : In) : Prop := ∃ n, Aim join h τ r 0 c n ∧ τ (addr h 0 c) x = some n
variable (join h τ τ' r) in
def Old : Prop := ∀ l i x n, Aim join h τ r l i n → τ' (addr h l i) x = some n → τ (addr h l i) x = some n
theorem Old.aim (o : Old h join τ τ' r) {l i n} (a : Aim join h τ' r l i n) : Aim join h τ r l i n := by
  induction a with
  | top => exact .top
  | left _ t ih => exact .left ih (o _ _ _ _ ih t)
  | right _ t ih => exact .right ih (o _ _ _ _ ih t)
theorem Old.split (o : Old h join τ τ' r) : Split join h τ' r → Split join h τ r :=
  fun ⟨l, i, x, x', n, d, a, t, t'⟩ => ⟨l, i, x, x', n, d, o.aim a, o _ _ _ _ (o.aim a) t, o _ _ _ _ (o.aim a) t'⟩
theorem Old.reach (o : Old h join τ τ' r) {c x} : Reach h join τ r c x ∨ ¬ Reach h join τ' r c x :=
  or_iff_not_imp_right.2 fun t => let ⟨n, a, t⟩ := not_not.1 t; ⟨n, o.aim a, o _ _ _ _ (o.aim a) t⟩
theorem Reach.unique (s : ¬ Split join h τ r) {c x x'} : Reach h join τ r c x → Reach h join τ r c x' → x = x' :=
  fun ⟨n, a, t⟩ ⟨_, a', t'⟩ => by_contra fun d => s ⟨_, _, _, _, n, d, a, t, a.unique s a' ▸ t'⟩
theorem reach_of_opens (s : ¬ Split join h τ r) {g : Addr → In → N} {c : Fin (2 ^ h)} {w} (a : Opens join h τ r g c w) :
    Reach h join τ r c w.1 := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  rw [← implied_fst] at a₂
  simp only [implied, Log.bind_snd, noted_snd, List.singleton_append, List.forall_mem_cons] at a₃
  exact ⟨_, (climb_unique s (by omega) rfl (a₁ ▸ c.2) a₂ a₂ a₃.2 a₃.2).1, a₃.1⟩
end Walk

variable (join) (e : (Acc × B) × Addr × In ⊕ Key Acc B N ↪ Z) (π : V → N) (o : V → Input h Msg × S → Y) (lift : S ↪ In)
  (W : Key Acc B N → List (Input h Msg × Y) → Prop)
abbrev low : (Acc × B) × Addr × In ↪ Z := Embedding.inl.trans e
abbrev tab (pk : Key Acc B N) (T : Tb Z V) := seen (tree (low e) pk.1.2 pk.1.1) π T
/-- The answer v under the key gives a wanted list on secrets that the table opens. -/
def Shown (T : Tb Z V) (pk : Key Acc B N) (v : V) : Prop :=
  ∃ w, W pk w ∧ ∀ z ∈ w, ∃ x, Reach h join (tab e π pk T) pk.2 z.1.1 (lift x) ∧ o v (z.1, x) = z.2
def Won (T : Tb Z V) (pk : Key Acc B N) : Prop := ∃ v, T (e (.inr pk)) = some v ∧ Shown join e π o lift W T pk v
variable (h) in
/-- The walk down from the key asks for n at the address of z. -/
def Hit (T : Tb Z V) (pk : Key Acc B N) (z : Z) (n : N) : Prop :=
  ∃ u, tree (low e) pk.1.2 pk.1.1 u = z ∧ ∃ l j, addr h l j = u.1 ∧ Aim join h (tab e π pk T) pk.2 l j n
variable {join e π o lift W} {T : Tb Z V} {z : Z} {v : V} {pk : Key Acc B N}
theorem miss (m : ¬ Hit h join e π T pk z (π v)) : Old h join (tab e π pk T) (tab e π pk (update T z (some v))) pk.2 := by
  intro l i x n a t
  by_cases c : tree (low e) pk.1.2 pk.1.1 (addr h l i, x) = z
  · obtain rfl : π v = n := by simpa [seen, c] using t
    exact absurd ⟨_, c, l, i, rfl, a⟩ m
  · simpa only [seen, update_of_ne c] using t
theorem won_new (m : ¬ Hit h join e π T pk z (π v)) (w : Won join e π o lift W (update T z (some v)) pk) :
    Won join e π o lift W T pk ∨ (e (.inr pk) = z ∧ Shown join e π o lift W T pk v) := by
  obtain ⟨u, t, w, a, b⟩ := w
  have s : Shown join e π o lift W T pk u := ⟨w, a, fun y hy => let ⟨x, c, d⟩ := b y hy; ⟨x, (miss m).reach.resolve_right (· c), d⟩⟩
  by_cases c : e (.inr pk) = z
  · obtain rfl : v = u := by simpa [c] using t
    exact .inr ⟨c, s⟩
  · exact .inl ⟨u, by rwa [update_of_ne c] at t, s⟩
variable {ν : PMF V} {μ ε : ℝ≥0∞}
/-- Keys that differ in their accounts, and whose trees are not split, ask for one value at z. -/
theorem hit_le (hh : h ≤ 31) (hμ : ∀ n, mean ν (fun y => ind (π y = n)) ≤ μ) (K : Key Acc B N → Prop)
    (one : ∀ k k', K k → K k' → k.1 = k'.1 → k = k') (s : ∀ k, K k → ¬ Split join h (tab e π k T) k.2) :
    mean ν (fun y => ind (∃ k, K k ∧ Hit h join e π T k z (π y))) ≤ μ := by
  by_cases n : ∃ n k, K k ∧ Hit h join e π T k z n
  · obtain ⟨n, k, a, u, b, c⟩ := n
    refine le_trans (mean_mono _ fun y _ => ind_mono fun ⟨k', a', u', b', c'⟩ => ?_) (hμ n)
    have := (low e).injective (b'.trans b.symm)
    obtain rfl := one _ _ a' a (congrArg (·.1) this :)
    obtain rfl : u' = u := congrArg Prod.snd this
    exact asked_unique hh (s _ a) c' c
  · exact mean_le _ fun y _ => (ind_neg fun t => n ⟨_, t⟩).trans_le zero_le
variable (ν o W ε) in
def Rare : Prop := ∀ pk (s : Fin (2 ^ h) → S), mean ν (fun v => ind (Bias.Meets (W pk) fun i => o v (i, s i.1))) ≤ ε
theorem shown_le [Nonempty S] (hε : Rare o W ν ε) (s : ¬ Split join h (tab e π pk T) pk.2) :
    mean ν (fun v => ind (Shown join e π o lift W T pk v)) ≤ ε := by
  refine le_trans (mean_mono _ fun v _ => ind_mono fun ⟨w, a, b⟩ => ⟨w, a, fun y hy => ?_⟩)
    (hε pk fun c => Classical.epsilon fun x => Reach h join (tab e π pk T) pk.2 c (lift x))
  obtain ⟨x, c, d⟩ := b y hy
  rw [← d, lift.injective (Reach.unique s c (Classical.epsilon_spec (p := fun x => Reach h join (tab e π pk T) pk.2 y.1.1 (lift x)) ⟨x, c⟩))]

/-! ## After registration -/
variable (join e π o lift W ε) (b : B) (r : Acc → N)
abbrev reg (a : Acc) : Key Acc B N := ((a, b), r a)
def Lost (T : Tb Z V) : Prop := ∃ a, Split join h (tab e π (reg b r a) T) (r a) ∨ Won join e π o lift W T (reg b r a)
variable (h) in
/-- Accounts with a secret to show, whose outputs are not drawn yet. -/
def waiting (T : Tb Z V) : Set Acc := {a | T (e (.inr (reg b r a))) = none ∧ ∃ c x, Reach h join (tab e π (reg b r a) T) (r a) c x}
def after (T : Tb Z V) : ℝ≥0∞ := min 1 (ind (Lost join e π o lift W b r T) + (waiting h join e π b r T).encard * ε)
variable {join e π o lift W ε}
theorem after_step [Nonempty S] (hh : h ≤ 31) (hμ : ∀ n, mean ν (fun y => ind (π y = n)) ≤ μ) (hε : Rare o W ν ε) (hW : ∀ pk, ¬ W pk [])
    (z T) : mean (ro (fun _ => ν) z T) (fun y => after join e π o lift W ε b r y.2) ≤ after join e π o lift W ε b r T + μ := by
  cases k : T z with
  | some v => rw [ro_some _ k, mean_pure]; exact le_self_add
  | none =>
  rw [ro_none _ k, mean_map]
  by_cases bad : Lost join e π o lift W b r T
  · exact (mean_le_one _ fun _ => min_le_left ..).trans (by simp [after, ind_pos bad])
  have ns a : ¬ Split join h (tab e π (reg b r a) T) (r a) := fun s => bad ⟨a, .inl s⟩
  let P a := e (.inr (reg b r a)) = z ∧ a ∈ waiting h join e π b r T
  let F (v : V) := ind (∃ a, P a ∧ Shown join e π o lift W T (reg b r a) v) + (waiting h join e π b r T \ {a | P a}).encard * ε
  have hit := hit_le (z := z) (T := T) hh hμ (fun k => ∃ a, k = reg b r a)
    (by rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ t; cases t; rfl) (by rintro _ ⟨a, rfl⟩; exact ns a)
  refine (mean_le_add_bad (g' := fun v => min 1 (F v)) _ (fun _ => min_le_left ..) fun v _ m => min_le_min_left _ ?_).trans
    (add_le_add (le_min (mean_le_one _ fun _ => min_le_left ..) ((mean_mono _ fun _ _ => min_le_right ..).trans ?_)) hit)
  · have m a : ¬ Hit h join e π T (reg b r a) z (π v) := fun t => m ⟨_, ⟨a, rfl⟩, t⟩
    refine add_le_add ?_ (mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard ?_)) le_rfl)
    · refine ind_mono fun ⟨a, t⟩ => ?_
      rcases t with t | t; · exact absurd ((miss (m a)).split t) (ns a)
      obtain ⟨c, w, x, y⟩ := (won_new (m a) t).resolve_left fun t => bad ⟨a, .inr t⟩
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil w fun d => hW _ (d ▸ x)
      exact ⟨a, ⟨c, by rw [c, k], _, _, (y u hu).choose_spec.1⟩, w, x, y⟩
    · rintro a ⟨t, c, x, u⟩
      have d : e (.inr (reg b r a)) ≠ z := fun d => by simp [d] at t
      exact ⟨⟨(update_of_ne d ..).symm.trans t, c, x, (miss (m a)).reach.resolve_right (· u)⟩, fun p => d p.1⟩
  · rw [mean_add_const, ind_neg bad, zero_add]
    by_cases p : ∃ a, P a
    · obtain ⟨a, p⟩ := p
      have one a' (p' : P a') : a' = a := by cases e.injective (p'.1.trans p.1.symm); rfl
      calc _ ≤ ε + (waiting h join e π b r T \ {a}).encard * ε := by
            gcongr
            · exact (mean_mono _ fun v _ => ind_mono fun ⟨a', p', s⟩ => one a' p' ▸ s).trans (shown_le hε (ns a))
            · rintro _ rfl; exact p
        _ = _ := by rw [← Set.encard_sdiff_singleton_add_one p.2]; push_cast; ring
    · refine (add_le_add (mean_le (c := 0) _ fun v _ => (ind_neg fun ⟨a, t, _⟩ => p ⟨a, t⟩).le) le_rfl).trans ?_
      rw [zero_add]; gcongr; exact Set.sdiff_subset

/-! ## Between the beacon and registration -/
variable (join e π o lift W μ ε) (q₀ : ℕ)
/-- The nodes and keys under the beacon that the table holds. -/
def held (T : Tb Z V) : Set ((Acc × B) × Addr × In ⊕ Key Acc B N) := {u | u.elim (·.1.2) (·.1.2) = b ∧ T (e u) ≠ none}
def Bad (n : ℕ) (T : Tb Z V) : Prop :=
  Coll (low e) π b T ∨ n < (held e b T).encard ∨ ∃ a r, Won join e π o lift W T ((a, b), r)
def active (T : Tb Z V) : Set Acc := {a | ∃ u, T (tree (low e) b a u) ≠ none}
def before (n : ℕ) (T : Tb Z V) : ℝ≥0∞ :=
  min 1 (ind (Bad join e π o lift W b n T) + rest q₀ μ n + ((q₀ - n : ℕ) + (active e b T).encard) * ε)
variable {join e π o lift W μ ε b q₀}
theorem coll_of_split {a r} : Split join h (tab e π ((a, b), r) T) r → Coll (low e) π b T := fun ⟨_, _, x, x', _, d, _, t, t'⟩ => by
  obtain ⟨y, t, q⟩ := Option.map_eq_some_iff.1 t
  obtain ⟨y', t', q'⟩ := Option.map_eq_some_iff.1 t'
  exact ⟨(a, _, x), (a, _, x'), y, y', by simpa using d, t, t', q.trans q'.symm⟩
/-- What a new answer v at z must meet to do harm through the held point u. -/
def Meet (T : Tb Z V) (z : Z) (v : V) : (Acc × B) × Addr × In ⊕ Key Acc B N → Prop
  | .inl y => some (π v) = (T (e (.inl y))).map π
  | .inr k => Hit h join e π T k z (π v)
theorem bad_new {n} (bad : ¬ Bad join e π o lift W b n T) (t : Bad join e π o lift W b (n + 1) (update T z (some v))) :
    (∃ u ∈ held e b T, Meet (h := h) (join := join) (e := e) (π := π) T z v u) ∨
      ∃ a r, e (.inr ((a, b), r)) = z ∧ Shown join e π o lift W T ((a, b), r) v := by
  have old {u w} (t : update T z (some v) (e u) = some w) : T (e u) = some w ∨ (e u = z ∧ v = w) := by
    by_cases c : e u = z
    · exact .inr ⟨c, by simpa [c] using t⟩
    · exact .inl (by rwa [update_of_ne c] at t)
  simp only [Bad, not_or, not_lt] at bad
  rcases t with ⟨y, y', w, w', d, t, t', q⟩ | big | ⟨a, r, t⟩
  · rcases old t with u | ⟨u, k⟩ <;> rcases old t' with u' | ⟨u', k'⟩
    · exact absurd ⟨y, y', w, w', d, u, u', q⟩ bad.1
    · exact .inl ⟨.inl ((y.1, b), y.2), ⟨rfl, fun c => by cases u.symm.trans c⟩, by rw [Meet, k', ← q]; exact (congrArg (Option.map π) u).symm⟩
    · exact .inl ⟨.inl ((y'.1, b), y'.2), ⟨rfl, fun c => by cases u'.symm.trans c⟩, by rw [Meet, k, q]; exact (congrArg (Option.map π) u').symm⟩
    · have := Sum.inl.inj (e.injective (u.trans u'.symm))
      exact absurd (Prod.ext (congrArg (·.1.1) this) (congrArg (·.2) this)) d
  · refine absurd big (not_lt.2 ?_)
    have : held e b (update T z (some v)) ⊆ held e b T ∪ {u | e u = z} := fun u hu => by
      obtain ⟨w, t⟩ := Option.ne_none_iff_exists'.1 hu.2
      exact (old t).imp (fun t => ⟨hu.1, by rw [t]; nofun⟩) And.left
    refine (Set.encard_le_encard this).trans ((Set.encard_union_le ..).trans ?_)
    push_cast; gcongr; · exact bad.2.1
    exact Set.encard_le_one_iff.2 fun _ _ t t' => e.injective (t.trans t'.symm)
  · by_cases m : Hit h join e π T ((a, b), r) z (π v)
    · obtain ⟨w, t, -⟩ := t
      refine .inl ⟨.inr _, ⟨rfl, ?_⟩, m⟩
      obtain ⟨u, rfl, -⟩ := m
      rw [(old t).resolve_right fun c => by cases e.injective c.1]; nofun
    · exact .inr ⟨a, r, (won_new m t).resolve_left fun t => bad.2.2 ⟨a, r, t⟩⟩
theorem before_step [Nonempty S] (hh : h ≤ 31) (hμ : ∀ n, mean ν (fun y => ind (π y = n)) ≤ μ) (hε : Rare o W ν ε) {n} (hn : n + 1 ≤ q₀)
    (z T) : mean (ro (fun _ => ν) z T) (fun y => before join e π o lift W μ ε b q₀ (n + 1) y.2) ≤ before join e π o lift W μ ε b q₀ n T := by
  have hr : rest q₀ μ n = n * μ + rest q₀ μ (n + 1) := by
    rw [rest, rest, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.cast_add (R := ℝ≥0∞), add_mul]
  have hq : ((q₀ - n : ℕ) : ℝ≥0∞) = (q₀ - (n + 1) : ℕ) + 1 := by norm_cast; omega
  cases k : T z with
  | some v =>
    rw [ro_some _ k, mean_pure, before, before, hr, hq]
    exact min_le_min_left _ (add_le_add (add_le_add (ind_mono (Or.imp_right (Or.imp_left (lt_trans (by exact_mod_cast n.lt_succ_self)))))
      le_add_self) (by gcongr; exact le_self_add))
  | none =>
  rw [ro_none _ k, mean_map]
  by_cases bad : Bad join e π o lift W b n T
  · exact (mean_le_one _ fun _ => min_le_left ..).trans (by simp [before, ind_pos bad, add_assoc])
  have nb := bad
  simp only [Bad, not_or, not_lt] at nb
  have fin : (held e b T).Finite := Set.finite_of_encard_le_coe nb.2.1
  let c : ℝ≥0∞ := ind (∃ pk, e (.inr pk) = z); let d : ℝ≥0∞ := ind (¬ ∃ pk, e (.inr pk) = z)
  have cd : c + d = 1 := by by_cases t : ∃ pk, e (.inr pk) = z <;> simp [c, d, ind, t]
  have act v : ((active e b (update T z (some v))).encard : ℝ≥0∞) ≤ (active e b T).encard + d := by
    have : active e b (update T z (some v)) ⊆ active e b T ∪ {a | ∃ u, tree (low e) b a u = z} := fun a ⟨u, t⟩ =>
      or_iff_not_imp_right.2 fun c => ⟨u, by rwa [update_of_ne fun q => c ⟨u, q⟩] at t⟩
    refine (ENat.toENNReal_le.2 ((Set.encard_le_encard this).trans (Set.encard_union_le ..))).trans ?_
    push_cast; gcongr
    by_cases t : ∃ pk, e (.inr pk) = z
    · rw [Set.eq_empty_of_forall_notMem (s := {a | _}) fun a q => by cases e.injective (q.choose_spec.trans t.choose_spec.symm)]; simp
    · rw [show d = ((1 : ℕ∞) : ℝ≥0∞) from (ind_pos t).trans ENat.toENNReal_one.symm]
      exact ENat.toENNReal_le.2 (Set.encard_le_one_iff.2 fun _ _ ⟨_, t⟩ ⟨_, t'⟩ => congrArg (·.1.1) ((low e).injective (t.trans t'.symm)))
  have one : mean ν (fun v => ind (∃ u ∈ fin.toFinset, Meet (h := h) (join := join) (e := e) (π := π) T z v u)) ≤ n * μ := by
    refine (mean_ind_exists_le ..).trans ((Finset.sum_le_sum (g := fun _ => μ) fun u hu => ?_).trans ?_)
    · rcases u with y | ⟨⟨a, b'⟩, r⟩
      · simp only [Meet]
        cases T (e (.inl y)) with
        | none => simp
        | some v => simpa using hμ (π v)
      · obtain rfl : b' = b := (fin.mem_toFinset.1 hu).1
        exact (mean_mono _ fun _ _ => ind_mono fun t => ⟨_, rfl, t⟩).trans (hit_le hh hμ (· = ((a, b'), r))
          (fun _ _ s t _ => s.trans t.symm) fun _ s t => nb.1 (coll_of_split (s ▸ t :)))
    · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
      have := nb.2.1; rw [fin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
  have two : mean ν (fun v => ind (∃ a r, e (.inr ((a, b), r)) = z ∧ Shown join e π o lift W T ((a, b), r) v)) ≤ c * ε := by
    by_cases t : ∃ a r, e (.inr ((a, b), r)) = z
    · obtain ⟨a, r, t⟩ := t
      rw [show c = 1 from ind_pos ⟨_, t⟩, one_mul]
      refine le_trans (mean_mono _ fun v _ => ind_mono fun ⟨a', r', t', s⟩ => ?_)
        (shown_le (join := join) (lift := lift) (pk := ((a, b), r)) hε fun s => nb.1 (coll_of_split s))
      cases e.injective (t'.trans t.symm); exact s
    · exact mean_le _ fun v _ => (ind_neg fun ⟨a, r, s, _⟩ => t ⟨a, r, s⟩).trans_le zero_le
  refine le_min (mean_le_one _ fun _ => min_le_left ..) (le_trans (mean_mono _ fun v _ => (min_le_right ..).trans (add_le_add (add_le_add
    (ind_mono fun t => (bad_new bad t).imp_left (Exists.imp fun _ => And.imp_left fin.mem_toFinset.2)) le_rfl)
    (mul_le_mul' (add_le_add le_rfl (act v)) le_rfl))) ?_)
  rw [mean_add_const, mean_add_const, ind_neg bad, hr, hq, ← cd]
  exact (add_le_add (add_le_add ((mean_ind_or_le ..).trans (add_le_add one two)) le_rfl) le_rfl).trans (le_of_eq (by ring))
theorem close_le {n} (r : Acc → N) (T) : after join e π o lift W ε b r T ≤ before join e π o lift W μ ε b q₀ n T := by
  have : waiting h join e π b r T ⊆ active e b T := fun a ⟨_, _, x, _, _, t⟩ => ⟨(_, x), fun q => by cases t.symm.trans (congrArg (Option.map π) q)⟩
  exact min_le_min_left _ (add_le_add (le_trans (ind_mono fun ⟨a, t⟩ => t.imp coll_of_split fun t => .inr ⟨a, _, t⟩) le_self_add)
    (mul_le_mul' (le_trans (ENat.toENNReal_le.2 (Set.encard_le_encard this)) le_add_self) le_rfl))
theorem beacon_le {χ : PMF B} (hχ : ∀ b, χ b ≤ μ) (hT : (Tab.dom T).Finite) :
    mean χ (fun b => before join e π o lift W μ ε b q₀ 0 T) ≤ (Tab.dom T).ncard * μ + (rest q₀ μ 0 + q₀ * ε) := by
  let f (x : Z) : Set B := {b | ∃ u, e u = x ∧ u.elim (·.1.2) (·.1.2) = b}
  refine le_trans (mean_mono (g' := fun b => ind (∃ x ∈ hT.toFinset, b ∈ f x) + (rest q₀ μ 0 + q₀ * ε)) _ fun b _ => ?_) ?_
  · by_cases t : ∃ x ∈ hT.toFinset, b ∈ f x
    · rw [ind_pos t]; exact (min_le_left ..).trans le_self_add
    have no u (s : u ∈ held e b T) : False := t ⟨_, hT.mem_toFinset.2 s.2, u, rfl, s.1⟩
    refine (min_le_right ..).trans (le_of_eq ?_)
    rw [ind_neg t, ind_neg, Set.eq_empty_of_forall_notMem (s := active e b T) fun a s => no (.inl _) ⟨rfl, s.choose_spec⟩]; · simp
    rintro (⟨_, -, _, -, -, s, -⟩ | s | ⟨_, _, _, s, -⟩)
    exacts [no (.inl _) ⟨rfl, fun q => by cases s.symm.trans q⟩, no _ (Set.encard_pos.1 s).choose_spec,
      no (.inr _) ⟨rfl, fun q => by cases s.symm.trans q⟩]
  · rw [mean_add_const]; gcongr
    refine (mean_ind_exists_le ..).trans ((Finset.sum_le_sum (g := fun _ => μ) fun x _ => ?_).trans_eq ?_)
    · simpa using mean_ind_mem_le χ hχ (f x) 1 (Set.encard_le_one_iff.2 fun b b' ⟨_, t, s⟩ ⟨_, t', s'⟩ => by
        cases e.injective (t.trans t'.symm); exact s.symm.trans s')
    · rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hT]
end Vrf.Hash.Audit.Timed
