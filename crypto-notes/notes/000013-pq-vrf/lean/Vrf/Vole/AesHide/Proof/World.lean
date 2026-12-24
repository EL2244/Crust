import Vrf.Vole.AesHide.Proof.Model
/-! # Cells in uniform tables: a cell that is far from the others has at least its plain chance -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Fintype Finset Function
open scoped ENNReal
variable {P : Params}

theorem holds_cell (ω : Ω P) (e : Σ z, V P z) : (cell e).Holds ω ↔ tab ω e.1 = e.2 := by
  rcases e with ⟨z | ⟨k, f, x⟩ | ⟨k, f, x⟩, y⟩
  · rfl
  all_goals cases f <;> simp only [cell, tab, Core.both, Cell.Holds, if_true, Bool.false_eq_true, if_false]
  all_goals first | rfl | exact ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
theorem agrees_tab (ω : Ω P) (D : Log (V P)) : Agrees (tab ω) D ↔ ∀ a ∈ D.map cell, a.Holds ω := by
  simp only [Agrees, ← holds_cell, List.forall_mem_map]

namespace Cell
/-- The values that a cell can have, the cell with another value, and the value in the tables. -/
@[reducible] def Val : Cell P → Type | hash z _ => z.Ans | whole .. => Equiv.Perm Blk | lo .. => Blk | hi .. => Blk
instance (a : Cell P) : Fintype a.Val := by cases a <;> (unfold Val; infer_instance)
def put : (a : Cell P) → a.Val → Cell P
  | hash z _, v => hash z v | lo k x _, v => lo k x v | hi k x _, v => hi k x v | whole k _, v => whole k v
def get (ω : Ω P) : (a : Cell P) → a.Val
  | hash z _ => ω.1 z | lo k x _ => ω.2.1 k x | hi k x _ => ω.2.2 k x | whole k _ => ω.2.2 k
theorem holds_put (ω : Ω P) (a : Cell P) (v : a.Val) : (a.put v).Holds ω ↔ a.get ω = v := by cases a <;> rfl
theorem card_val (a : Cell P) : card a.Val = a.size := by
  rw [← Nat.card_eq_fintype_card]; cases a <;> rfl
end Cell
/-- A change at one place by an involution. -/
theorem twist {A : Type} [DecidableEq A] {B : A → Type} (a : A) {s : B a → B a} (h : Involutive s) :
    Involutive fun f : (x : A) → B x => update f a (s (f a)) := fun f => by simp [h (f a)]
theorem swap_mul (y y' : Blk) : Involutive fun π : Equiv.Perm Blk => Equiv.swap y y' * π := fun π => by simp
theorem swap_keeps {π : Equiv.Perm Blk} {x y v x' y' : Blk} (h : π x = v) (h' : π x' = y') (f : x ≠ x' ∧ y ≠ y') :
    (Equiv.swap v y * π) x' = y' := by
  rw [Equiv.Perm.mul_apply, h', Equiv.swap_apply_of_ne_of_ne _ f.2.symm]
  rintro rfl; exact f.1 (π.injective (h.trans h'.symm))
theorem exists_move (a : Cell P) (v : a.Val) : ∃ s : Ω P → Ω P, Involutive s ∧ ∀ ω, (a.put v).Holds ω →
    a.Holds (s ω) ∧ ∀ b, a.Far b → b.Holds ω → b.Holds (s ω) := by
  cases a with
  | hash z y =>
    change z.Ans at v
    refine ⟨fun ω => (update ω.1 z (Equiv.swap v y (ω.1 z)), ω.2), fun ω => Prod.ext (twist z (s := Equiv.swap v y) (Equiv.swap_apply_self v y) ω.1) rfl,
      fun ω h => ⟨?_, fun b f hb => ?_⟩⟩
    · simp only [Cell.Holds, update_self]; rw [show ω.1 z = v from h]; exact Equiv.swap_apply_left ..
    · cases b <;> first | exact hb | exact (update_of_ne (Ne.symm f) ..).trans hb
  | lo k x y =>
    change Blk at v
    refine ⟨fun ω => (ω.1, update ω.2.1 k (Equiv.swap v y * ω.2.1 k), ω.2.2),
      fun ω => Prod.ext rfl (Prod.ext (twist k (swap_mul v y) ω.2.1) rfl), fun ω h => ⟨?_, fun b f hb => ?_⟩⟩
    · simp only [Cell.Holds, update_self, Equiv.Perm.mul_apply]; rw [show ω.2.1 k x = v from h]; exact Equiv.swap_apply_left ..
    · cases b with
      | lo k' x' y' =>
        by_cases e : k = k'
        · subst e; simp only [Cell.Holds, update_self]; exact swap_keeps h hb (f rfl)
        · simp only [Cell.Holds, update_of_ne (Ne.symm e)]; exact hb
      | _ => exact hb
  | hi k x y =>
    change Blk at v
    refine ⟨fun ω => (ω.1, ω.2.1, update ω.2.2 k (Equiv.swap v y * ω.2.2 k)),
      fun ω => Prod.ext rfl (Prod.ext rfl (twist k (swap_mul v y) ω.2.2)), fun ω h => ⟨?_, fun b f hb => ?_⟩⟩
    · simp only [Cell.Holds, update_self, Equiv.Perm.mul_apply]; rw [show ω.2.2 k x = v from h]; exact Equiv.swap_apply_left ..
    · cases b with
      | hi k' x' y' =>
        by_cases e : k = k'
        · subst e; simp only [Cell.Holds, update_self]; exact swap_keeps h hb (f rfl)
        · simp only [Cell.Holds, update_of_ne (Ne.symm e)]; exact hb
      | whole k' π => simp only [Cell.Holds, update_of_ne (Ne.symm f)]; exact hb
      | _ => exact hb
  | whole k y =>
    change Equiv.Perm Blk at v
    refine ⟨fun ω => (ω.1, ω.2.1, update ω.2.2 k (Equiv.swap v y (ω.2.2 k))),
      fun ω => Prod.ext rfl (Prod.ext rfl (twist k (s := Equiv.swap v y) (fun a => Equiv.swap_apply_self v y a) ω.2.2)), fun ω h => ⟨?_, fun b f hb => ?_⟩⟩
    · simp only [Cell.Holds, update_self]; rw [show ω.2.2 k = v from h]; exact Equiv.swap_apply_left ..
    · cases b with
      | hi k' x' y' => simp only [Cell.Holds, update_of_ne (Ne.symm f)]; exact hb
      | whole k' π => simp only [Cell.Holds, update_of_ne (Ne.symm f)]; exact hb
      | _ => exact hb

variable [Fintype (Pt P)]
def mass (l : List (Cell P)) : ℝ≥0∞ := mean (μ P) fun ω => ind (∀ a ∈ l, a.Holds ω)
theorem mass_put_le (a : Cell P) (v : a.Val) {l : List (Cell P)} (h : ∀ b ∈ l, a.Far b) : mass (a.put v :: l) ≤ mass (a :: l) := by
  obtain ⟨s, hs, H⟩ := exists_move a v
  refine le_trans ?_ (mean_unif_equiv hs.toPerm _).le
  refine mean_mono _ fun ω _ => ind_mono fun x => ?_
  rw [List.forall_mem_cons] at x ⊢
  exact ⟨(H ω x.1).1, fun b hb => (H ω x.1).2 b (h b hb) (x.2 b hb)⟩
theorem sum_mass_put (a : Cell P) (l : List (Cell P)) : ∑ v, mass (a.put v :: l) = mass l := by
  unfold mass; rw [← mean_sum]
  refine mean_congr _ fun ω _ => ?_
  simp only [List.forall_mem_cons, Cell.holds_put, ind_and]
  rw [← Finset.sum_mul, Finset.sum_eq_single (a.get ω) (fun v _ hv => ind_neg (Ne.symm hv)) (by simp), ind_pos rfl, one_mul]
theorem mass_le (a : Cell P) {l : List (Cell P)} (h : ∀ b ∈ l, a.Far b) : mass l ≤ a.size * mass (a :: l) := by
  rw [← sum_mass_put a, ← a.card_val]
  exact (Finset.sum_le_card_nsmul _ _ _ fun v _ => mass_put_le a v h).trans (by simp)
theorem mass_le_all (l₀ : List (Cell P)) : ∀ l : List (Cell P), l.Pairwise Cell.Far → (∀ a ∈ l, ∀ b ∈ l₀, a.Far b) →
    mass l₀ ≤ ((l.map Cell.size).prod : ℕ) * mass (l ++ l₀)
  | [], _, _ => by simp
  | a :: l, h, h' => by
    rw [List.pairwise_cons] at h
    refine (mass_le_all l₀ l h.2 fun b hb => h' b (.tail _ hb)).trans ?_
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, mul_comm (a.size : ℝ≥0∞), mul_assoc]
    exact mul_le_mul_right (mass_le a fun b hb => (List.mem_append.1 hb).elim (h.1 b) (h' a (.head _) b)) _
theorem upon_holds (D : Log (V P)) (l : List (Cell P)) :
    upon (μ P) tab D (fun ω => ind (∀ a ∈ l, a.Holds ω)) = mass (l ++ D.map cell) :=
  mean_congr _ fun ω _ => by rw [← ind_and, agrees_tab, List.forall_mem_append, and_comm]
theorem upon_one (D : Log (V P)) : upon (μ P) tab D (fun _ => 1) = mass (D.map cell) := by
  simpa using upon_holds D []
/-- **Planting.** -/
theorem plant {D : Log (V P)} {l : List (Cell P)} (h : Apart D l) :
    upon (μ P) tab D (fun _ => 1) ≤ upon (μ P) tab D (weight l) := by
  unfold weight
  rw [upon_mul, upon_holds, upon_one]
  exact mass_le_all _ l h.1 fun a ha b hb => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb; exact h.2 a ha e he
/-- A cell that is far from D with each value has each value with the same chance. -/
theorem fresh_le {D : Log (V P)} (a : Cell P) (h : ∀ v, ∀ e ∈ D, (a.put v).Far (cell e)) :
    upon (μ P) tab D (fun ω => ind (a.Holds ω)) ≤ (a.size : ℝ≥0∞)⁻¹ * upon (μ P) tab D fun _ => 1 := by
  have e : upon (μ P) tab D (fun ω => ind (a.Holds ω)) = mass (a :: D.map cell) := by simpa using upon_holds D [a]
  have k (v : a.Val) : mass (a :: D.map cell) ≤ mass (a.put v :: D.map cell) := by
    have : ∃ v', (a.put v).put v' = a := by cases a <;> exact ⟨_, rfl⟩
    obtain ⟨v', e'⟩ := this
    have := mass_put_le (a.put v) v' (l := D.map cell) fun b hb => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb; exact h v e he
    rwa [e'] at this
  have pos : (a.size : ℝ≥0∞) ≠ 0 := by cases a <;> exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [e, upon_one, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl pos) (.inl (ENNReal.natCast_ne_top _)),
    ← sum_mass_put a (D.map cell), ← a.card_val, mul_comm]
  exact le_trans (by rw [nsmul_eq_mul, Finset.card_univ]) (Finset.card_nsmul_le_sum univ _ _ fun v _ => k v)
theorem card_blk : (card Blk : ℝ≥0∞) = 2 ^ 128 := by
  rw [card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem card_dg : (card Dg : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
/-- A block under a key of AES-256 that was not used. -/
theorem key_le {D : Log (V P)} {σ : Dg} (h : ∀ e ∈ D, ∀ x, e.1 ≠ .inr (.inr (σ, x))) (x k : Blk) :
    upon (μ P) tab D (fun ω => ind (ω.2.2 σ x = k)) ≤ (2 ^ 128)⁻¹ * upon (μ P) tab D fun _ => 1 := by
  rw [← card_blk, ← Nat.card_eq_fintype_card]
  refine fresh_le (.hi σ x k) fun v e he => ?_
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, y⟩
  · trivial
  · cases f <;> trivial
  · cases f <;> exact fun e => (h _ he _ (by rw [e])).elim
omit [Fintype (Pt P)] in
theorem length_names (e : Σ z, V P z) : (names e).length ≤ 2 := by
  rcases e with ⟨z | z | z, y⟩
  · cases z <;> simp [names]
  all_goals simp [names]
theorem hit_names {N : ℕ} (z : Z P) (D₀ D : Log (V P)) (hN : D.length ≤ N) (sub : ∀ e ∈ D₀, e ∈ D) :
    upon (μ P) tab D₀ (fun ω => ind (Hit ⟨z, tab ω z⟩ D)) ≤ 2 * N / 2 ^ 256 * upon (μ P) tab D₀ fun _ => 1 := by
  by_cases new : ∀ e' ∈ D, e'.1 ≠ z
  swap
  · exact (upon_mono (f' := fun _ => 0) fun ω _ => (ind_neg fun h => new h.1).le).trans (by simp [upon])
  have key (y : Pt P) (hz : z = .inl y) (c : y.Ans ≃ Dg) (hc : ∀ v d, d ∈ digest ⟨.inl y, v⟩ → c v = d) :
      upon (μ P) tab D₀ (fun ω => ind (Hit ⟨z, tab ω z⟩ D)) ≤ 2 * N / 2 ^ 256 * upon (μ P) tab D₀ fun _ => 1 := by
    subst hz
    let T := (D.flatMap names).toFinset
    calc _ ≤ upon (μ P) tab D₀ fun ω => ∑ d ∈ T, ind ((Cell.hash y (c.symm d)).Holds ω) :=
          upon_mono fun ω _ => (ind_mono fun ⟨_, d, hd, e, he, hs⟩ => ⟨d, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, hs⟩),
            (c.eq_symm_apply).2 (hc _ d hd)⟩).trans (ind_exists_mem_le T _)
      _ ≤ ∑ d ∈ T, (2 ^ 256)⁻¹ * upon (μ P) tab D₀ fun _ => 1 := by
          rw [upon_sum]
          refine Finset.sum_le_sum fun d _ => (fresh_le _ fun v e he => ?_).trans_eq ?_
          · rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, y'⟩
            · exact fun e => new _ (sub _ he) (congrArg _ e.symm)
            all_goals cases f <;> trivial
          · rw [← card_dg, ← Nat.card_eq_fintype_card, ← Nat.card_congr c]; rfl
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
          gcongr
          have : T.card ≤ 2 * N := by
            refine (List.toFinset_card_le _).trans ?_
            rw [List.length_flatMap]
            refine (List.sum_le_card_nsmul _ 2 fun x hx => ?_).trans (by simp; omega)
            obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; exact length_names e
          exact_mod_cast this
  have none (h : ∀ v, digest ⟨z, v⟩ = none) :
      upon (μ P) tab D₀ (fun ω => ind (Hit ⟨z, tab ω z⟩ D)) ≤ 2 * N / 2 ^ 256 * upon (μ P) tab D₀ fun _ => 1 :=
    (upon_mono (f' := fun _ => 0) fun ω _ => (ind_neg fun ⟨_, d, hd, _⟩ => by simp [h] at hd).le).trans (by simp [upon])
  rcases z with y | z
  · cases y <;> first | exact none fun _ => rfl | exact key _ rfl (Equiv.refl Dg) fun v d h => Option.some.inj h
  · exact none fun _ => rfl
theorem hit_le {N : ℕ} (z : Z P) (D : Log (V P)) (hN : D.length ≤ N) :
    upon (μ P) tab D (fun ω => ind (Hit ⟨z, tab ω z⟩ D)) ≤ 2 * N / 2 ^ 256 * upon (μ P) tab D fun _ => 1 := hit_names z D D hN fun _ => id
end Vrf.Vole.Cipher
