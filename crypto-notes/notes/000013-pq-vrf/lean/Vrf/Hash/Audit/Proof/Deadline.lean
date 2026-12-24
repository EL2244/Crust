import Vrf.Hash.Audit.Proof.Split
/-! The deadline. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Y Acc B S In N α : Type} (e : (Acc × B) × Addr × In ↪ X) (π : Y → N) (join : N × N ↪ In) (h q₀ : ℕ) (μ : ℝ≥0∞)

theorem le_of_spread {β : Type} {l : PMF β} {μ : ℝ} (h : Spread l μ) (a) : l a ≤ .ofReal μ :=
  (ENNReal.ofReal_toReal (l.apply_ne_top a)).ge.trans (ENNReal.ofReal_le_ofReal (h a))
/-- The points under the beacon b that the table holds. -/
def held (b : B) (T : Tb X Y) : Set (Acc × Addr × In) := {z | T (e ((z.1, b), z.2)) ≠ none}
def Coll (b : B) (T : Tb X Y) : Prop := ∃ z z' y y', z ≠ z' ∧ T (e ((Prod.fst z, b), z.2)) = some y ∧
  T (e ((Prod.fst z', b), z'.2)) = some y' ∧ π y = π y'
abbrev tree (b : B) (a : Acc) (z : Addr × In) : X := e ((a, b), z)
abbrev Late (b : B) (r : Acc → N) (T : Tb X Y) : Prop := False ∨ ∃ a r', r' = r a ∧ Split join h (seen (tree e b a) π T) r'
def rest (n : ℕ) : ℝ≥0∞ := (∑ i ∈ Finset.Ico n q₀, i : ℕ) * μ
/-- What the owner has won, and may still win before the deadline. -/
def pot : (Option B × Option (Acc → N) × ℕ) × Tb X Y → ℝ≥0∞
  | ((none, _), T) => (Tab.dom T).ncard * μ + rest q₀ μ 0
  | ((some b, none, n), T) => if n ≤ q₀ then ind (Coll e π b T ∨ n < (held e b T).encard) + rest q₀ μ n else 0
  | ((some b, some r, n), T) => if n ≤ q₀ then ind (Late e π join h b r T) else 0
variable {ν : X → PMF Y} {μ} (hμ : ∀ x n, mean (ν x) (fun y => ind (π y = n)) ≤ μ)
include hμ
theorem late_step (hh : h ≤ 31) (b r x T) : mean (ro ν x T) (fun y => ind (Late e π join h b r y.2)) ≤ ind (Late e π join h b r T) + μ :=
  split_step ν π (e := tree e b) (fun _ _ _ _ t => by cases e.injective t; exact ⟨rfl, rfl⟩) hμ hh (fun a r' => r' = r a) False
    (fun _ _ _ _ a b => a.trans b.symm) x T
theorem coll_step (b : B) (n : ℕ) (x) (T : Tb X Y) : mean (ro ν x T) (fun y => ind (Coll e π b y.2 ∨ (n + 1 : ℕ) < (held e b y.2).encard)) ≤
    ind (Coll e π b T ∨ n < (held e b T).encard) + n * μ := by
  by_cases bad : Coll e π b T ∨ n < (held e b T).encard
  · rw [ind_pos bad]; exact (mean_ind_le_one ..).trans le_self_add
  rw [not_or, not_lt] at bad
  cases k : T x with
  | some v =>
    rw [ro_some ν k, mean_pure]
    exact (ind_mono (Or.imp_right (lt_trans (by exact_mod_cast n.lt_succ_self)))).trans le_self_add
  | none =>
    rw [ro_none ν k, mean_map]
    have fin : (held e b T).Finite := Set.finite_of_encard_le_coe bad.2
    calc _ ≤ mean (ν x) fun y => ind (∃ z ∈ fin.toFinset, some (π y) = (T (e ((z.1, b), z.2))).map π) := mean_mono _ fun y _ => ind_mono ?_
      _ ≤ ∑ z ∈ fin.toFinset, μ := (mean_ind_exists_le ..).trans (Finset.sum_le_sum fun z _ => ?_)
      _ ≤ n * μ := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        have := bad.2; rw [fin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
      _ ≤ _ := le_add_self
    · have old {z : Acc × Addr × In} {v} (t : update T x (some y) (e ((z.1, b), z.2)) = some v) :
          T (e ((z.1, b), z.2)) = some v ∨ (e ((z.1, b), z.2) = x ∧ y = v) := by
        by_cases c : e ((z.1, b), z.2) = x
        · exact .inr ⟨c, by simpa [c] using t⟩
        · exact .inl (by rwa [update_of_ne c] at t)
      rintro (⟨z, z', v, v', d, t, t', q⟩ | big)
      · rcases old t with u | ⟨u, k⟩ <;> rcases old t' with u' | ⟨u', k'⟩
        · exact absurd ⟨z, z', v, v', d, u, u', q⟩ bad.1
        · exact ⟨z, by simp [held, u], by simp [u, q, k']⟩
        · exact ⟨z', by simp [held, u'], by simp [u', q, k]⟩
        · have := e.injective (u.trans u'.symm)
          exact absurd (Prod.ext (congrArg (·.1.1) this) (congrArg (·.2) this)) d
      · refine absurd big (not_lt.2 ?_)
        have : held e b (update T x (some y)) ⊆ held e b T ∪ {z | e ((z.1, b), z.2) = x} := fun z hz => by
          obtain ⟨v, t⟩ := Option.ne_none_iff_exists'.1 hz
          exact (old t).imp (fun t => by simp [held, t]) And.left
        refine (Set.encard_le_encard this).trans ((Set.encard_union_le ..).trans ?_)
        push_cast; gcongr; · exact bad.2
        refine Set.encard_le_one_iff.2 fun z z' t t' => ?_
        have := e.injective (t.trans t'.symm)
        exact Prod.ext (congrArg (·.1.1) this) (congrArg (·.2) this)
    · cases T (e ((z.1, b), z.2)) with
      | none => simp
      | some v => simpa using hμ x (π v)
omit hμ in
theorem beacon_step {χ : PMF B} (hχ : ∀ b, χ b ≤ μ) {T : Tb X Y} (fin : (Tab.dom T).Finite) :
    mean χ (fun b => ind (Coll e π b T ∨ (0 : ℕ) < (held e b T).encard)) ≤ (Tab.dom T).ncard * μ := by
  let f (x : X) : Set B := {b | ∃ a z, e ((a, b), z) = x}
  calc _ ≤ mean χ fun b => ind (∃ x ∈ fin.toFinset, b ∈ f x) := mean_mono _ fun b _ => ind_mono ?_
    _ ≤ ∑ x ∈ fin.toFinset, μ := (mean_ind_exists_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ fin]
  · rintro (⟨z, -, y, -, -, t, -⟩ | t)
    · exact ⟨e ((z.1, b), z.2), by simp [Tab.dom, t], _, _, rfl⟩
    · obtain ⟨z, t⟩ := Set.encard_pos.1 t
      exact ⟨_, (Set.Finite.mem_toFinset _).2 t, _, _, rfl⟩
  · simpa using mean_ind_mem_le χ hχ (f x) 1 (Set.encard_le_one_iff.2 fun b b' ⟨_, _, t⟩ ⟨_, _, t'⟩ =>
      congrArg (·.1.2) (e.injective (t.trans t'.symm)))
variable (lift : S ↪ In) (χ : PMF B)
abbrev game := deadline (fun s a x => π <$> call (R := fun _ => Y) (e (s, a, x))) lift join χ h q₀
theorem last_le (hh : h ≤ 31) [Nonempty Y] (a s T) : mean (lawWith (ro ν) ((game e π join h q₀ lift χ).last a s) T) (fun r => ind r.1) ≤
    pot e π join h q₀ μ (s, T) + (2 * (h + 1) : ℕ) * μ := by
  obtain ⟨a, c, w, w'⟩ := a
  obtain ⟨_ | b, _ | r, n⟩ := s <;> try exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
  have key : ∀ y ∈ (lawWith (ro ν) ((game e π join h q₀ lift χ).last (a, c, w, w') (some b, some r, n)) T).support,
      y.1 → n ≤ q₀ ∧ Late e π join h b r y.2 := fun y hy t => by
    obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨g, ag⟩ := agree_fill v.2
    exact ⟨t.1, .inr ⟨a, _, rfl, split_of_opens (opens_of_accepts ν (tree e b a) π hu t.2.1 (run_le ν (r := v) _ hv) ag)
      (opens_of_accepts ν (tree e b a) π hv t.2.2.1 (fun _ _ h => h) ag) fun q => t.2.2.2
        (Prod.ext (lift.injective (Prod.mk.inj q).1) (Prod.mk.inj q).2)⟩⟩
  by_cases hn : n ≤ q₀
  · refine (mean_mono _ fun y hy => ind_mono fun t => (key y hy t).2).trans ?_
    simp only [pot, hn, if_true]
    refine mean_lawWith_le_calls (o := All) (Ψ := fun T => ind (Late e π join h b r T)) (Inv := fun _ _ => True) (c := All) (n := 2 * (h + 1))
      (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => by simpa using late_step e π join h hμ hh b r x T) ?_ ?_ trivial <;>
    exact Law.calls_mono (calls_seq (calls_accepts (tree e b a) π ..) fun _ =>
      (Cost.calls _ All).bind_pure (calls_accepts (tree e b a) π ..)) (by omega)
  · exact mean_le _ fun y hy => (ind_neg fun t => hn (key y hy t).1).trans_le zero_le
omit hμ in
theorem under_inl (x s T) : under (ro ν) (game e π join h q₀ lift χ).host (.inl x) (s, T) = (ro ν x T).map fun y =>
    (y.1, (if s.1.isSome ∧ s.2.1.isNone then (s.1, s.2.1, s.2.2 + 1) else s : Option B × Option (Acc → N) × ℕ), y.2) :=
  (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_call ..)))).trans (PMF.map_comp ..)
omit hμ in
theorem under_beacon (s T) : under (ro ν) (game e π join h q₀ lift χ).host (.inr .beacon) ((none, s), T) = χ.map fun b =>
    (b, (some b, s), T) :=
  (congrArg (PMF.map _) ((lawWith_map ..).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)
theorem host_le (hh : h ≤ 31) (hχ : ∀ b, χ b ≤ μ) (x) (u : (Option B × Option (Acc → N) × ℕ) × Tb X Y)
    (i : (Tab.dom u.2).Finite ∧ (u.1.1 = none → u.1.2 = (none, 0))) :
    mean (under (ro ν) (game e π join h q₀ lift χ).host x u) (fun r => pot e π join h q₀ μ r.2) ≤
      pot e π join h q₀ μ u + (x.isLeft).toNat * μ := by
  obtain ⟨⟨ob, or, n⟩, T⟩ := u
  rcases x with x | _ | r'
  · refine ((congrArg (mean · _) (under_inl e π join h q₀ lift χ x (ob, or, n) T)).trans (mean_map ..)).le.trans ?_
    simp only [Sum.isLeft_inl, Bool.toNat_true, Nat.cast_one, one_mul]
    rcases ob with _ | b
    · refine mean_le _ fun y hy => ?_
      simp only [pot, Option.isSome_none, Bool.false_eq_true, false_and, if_false, (mem_ro ν hy).1, Tab.dom_update]
      rw [add_right_comm, ← add_one_mul]; gcongr; exact_mod_cast Set.ncard_insert_le ..
    rcases or with _ | r
    · simp only [pot, Option.isSome_some, Option.isNone_none, and_self, if_true]
      by_cases hn : n + 1 ≤ q₀
      · simp only [hn, show n ≤ q₀ by omega, if_true, mean_add_const, rest]
        rw [Finset.sum_eq_sum_Ico_succ_bot hn, Nat.cast_add (R := ℝ≥0∞), add_mul, ← add_assoc]
        exact (add_le_add_left (coll_step e π hμ b n x T) _).trans le_self_add
      · simp [hn]
    · simp only [pot, Option.isNone_some, Bool.false_eq_true, and_false, if_false]
      split
      · exact late_step e π join h hμ hh b r x T
      · simp
  · rcases ob with _ | b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (i.2 rfl)
      refine ((congrArg (mean · _) (under_beacon e π join h q₀ lift χ _ T)).trans (mean_map ..)).le.trans ?_
      simp only [pot, zero_le, if_true, mean_add_const]
      exact (add_le_add_left (beacon_step e π hχ i.1) _).trans le_self_add
    · exact (mean_map ..).le.trans ((mean_pure ..).le.trans le_self_add)
  · refine (mean_map ..).le.trans ((mean_pure ..).le.trans (le_trans ?_ le_self_add))
    rcases ob with _ | b; · exact le_rfl
    rcases or with _ | r; swap; · exact le_rfl
    simp only [pot, Option.isSome_some, Option.isNone_none, and_self, if_true]
    split; swap; · exact le_rfl
    refine le_trans (ind_mono ?_) le_self_add
    rintro (⟨⟨⟩⟩ | ⟨a, _, -, l, j, x, x', m, d, -, t, t'⟩)
    obtain ⟨y, t, q⟩ := Option.map_eq_some_iff.1 t
    obtain ⟨y', t', q'⟩ := Option.map_eq_some_iff.1 t'
    exact .inl ⟨(a, _, x), (a, _, x'), y, y', by simpa using d, t, t', q.trans q'.symm⟩
omit hμ
theorem host_inv (x) (u : (Option B × Option (Acc → N) × ℕ) × Tb X Y)
    (i : (Tab.dom u.2).Finite ∧ (u.1.1 = none → u.1.2 = (none, 0))) : ∀ r ∈ (under (ro ν) (game e π join h q₀ lift χ).host x u).support,
    (Tab.dom r.2.2).Finite ∧ (r.2.1.1 = none → r.2.1.2 = (none, 0)) := by
  obtain ⟨⟨ob, or, n⟩, T⟩ := u
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | _ | r'
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hw
    rw [lawWith_call] at hy
    exact ⟨by rw [(mem_ro ν hy).1, Tab.dom_update]; exact i.1.insert _, by cases ob <;> cases or <;> simp_all⟩
  · cases ob with
    | none =>
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hw
      rw [lawWith_sample] at hy
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨i.1, nofun⟩
    | some b => cases mem_lawWith_pure.1 hw; exact i
  · cases mem_lawWith_pure.1 hw; exact ⟨i.1, by cases ob <;> cases or <;> simp_all⟩
theorem deadline_holds : Deadline := fun X Y Acc B S In N _ _ e π lift join χ h q₀ q μ A hh hχ hY hA => by
  have h0 : 0 ≤ μ := ENNReal.toReal_nonneg.trans (hχ χ.support_nonempty.some)
  have hμ (_ : X) (n) : mean (unif Y) (fun y => ind (π y = n)) ≤ .ofReal μ := by
    have := le_of_spread hY n; rwa [← mean_ind_eq, mean_map] at this
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine (mean_pure ..).le.trans ((mean_lawWith_seq _ _ ((A ()).serve (game e π join h q₀ lift χ).host (none, none, 0)) _ _).le.trans ?_)
  refine (mean_mono _ fun r _ => last_le e π join h q₀ hμ lift χ hh r.1.1 r.1.2 r.2).trans ?_
  rw [mean_add_const]
  refine (add_le_add_left ((mean_lawWith_serve ..).le.trans (mean_lawWith_le_calls (o := Sum.isLeft) (c := Sum.isLeft)
    (Ψ := pot e π join h q₀ (.ofReal μ)) (Inv := fun _ u => (Tab.dom u.2).Finite ∧ (u.1.1 = none → u.1.2 = (none, 0)))
    (fun x u _ _ i => host_inv e π join h q₀ lift χ x u i) (fun x u _ _ i => host_le e π join h q₀ hμ lift χ hh (le_of_spread hχ) x u i)
    hA hA ⟨by simp [Tab.dom], fun _ => rfl⟩)) _).trans ?_
  have s : ((∑ i ∈ Finset.Ico 0 q₀, i : ℕ) : ℝ) ≤ q₀ ^ 2 / 2 := by
    have := Finset.sum_range_id_mul_two q₀
    rw [← Finset.range_eq_Ico, le_div_iff₀ two_pos]
    exact_mod_cast this.le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  simp only [pot, Tab.dom, ne_eq, not_true_eq_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_zero, zero_mul, zero_add, rest]
  rw [← add_mul, ← add_mul, ← add_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ← Nat.cast_add, ← ENNReal.ofReal_natCast]
  gcongr; push_cast at s ⊢; linarith
theorem deadline192 : Deadline192 := fun X Acc e q A hA => by
  refine (deadline_holds X Node Acc Node Half _ (Str 24) e (cut 24 ·) .inl .inr (unif Node) 20 (2 ^ 80) q (1 / 2 ^ 192) A (by decide)
    (spread_unif _ (by rw [card_str]; norm_num)) (spread_cut 24 8) hA).trans (le_of_eq ?_)
  push_cast; ring
end Vrf.Hash.Audit
