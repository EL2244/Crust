import Vrf.Vole.AesHide.Proof.Last
import Vrf.Vole.AesHide.Proof.Pads
/-! # A call that meets a hidden answer at a leaf or label is paid by a guess at a uniform string -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {σ : Type} {ν : ℕ}

/-- The chance Q of a union of independent events, and the sum S of their chances. -/
def Near (Q S : ℝ≥0∞) : Prop := Q ≤ S ∧ S ≤ Q + S ^ 2
theorem Near.or {α β : Type} {p : PMF α} {p' : PMF β} {A : α → Prop} {B : β → Prop} {S S'} (h : Near (mean p fun a => ind (A a)) S)
    (h' : Near (mean p' fun b => ind (B b)) S') : Near (mean p fun a => mean p' fun b => ind (A a ∨ B b)) (S + S') := by
  have e : (mean p fun a => mean p' fun b => ind (A a ∨ B b)) + (mean p fun a => ind (A a)) * (mean p' fun b => ind (B b)) =
      (mean p fun a => ind (A a)) + mean p' fun b => ind (B b) := by
    rw [← mean_mul_const, ← mean_add, ← mean_add_const]
    refine mean_congr _ fun a _ => ?_
    rw [← mean_mul, ← mean_add, add_comm (ind (A a)), ← mean_add_const]
    exact mean_congr _ fun b _ => by by_cases A a <;> by_cases B b <;> simp [*]
  refine ⟨le_self_add.trans (e.trans_le (add_le_add h.1 h'.1)), (add_le_add h.2 h'.2).trans ?_⟩
  rw [add_add_add_comm, ← e, add_assoc]
  refine add_le_add_right ((add_le_add_left (mul_le_mul' h.1 h'.1) _).trans ?_) _
  exact le_self_add.trans_eq (show S * S' + (S ^ 2 + S' ^ 2) + S * S' = _ by ring)
theorem near_pi {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → List Blk) (h : ∀ j, (A j).Nodup) (s : Finset ι) :
    Near (mean (unif (ι → Blk)) fun p => ind (∃ j ∈ s, p j ∈ A j)) ((∑ j ∈ s, (A j).length : ℕ) / 2 ^ 128) := by
  induction s using Finset.induction_on with
  | empty => simp [Near]
  | insert a s ha ih =>
    have up (g : (ι → Blk) → ℝ≥0∞) : mean (unif (ι → Blk)) g = mean (unif Blk) fun b => mean (unif (ι → Blk)) fun f => g (update f a b) := by
      have e : Involutive fun u : Blk × (ι → Blk) => (u.2 a, update u.2 a u.1) := fun u => by simp
      have := mean_unif_equiv e.toPerm fun u => g u.2
      rw [mean_unif_prod, mean_unif_prod] at this
      exact (mean_const _ _).symm.trans this.symm
    have one : mean (unif Blk) (fun b => ind (b ∈ A a)) = (A a).length / 2 ^ 128 := by
      have : ∀ b, ind (b ∈ A a) = ∑ y ∈ (A a).toFinset, ind (b = y) := fun b => by
        by_cases m : b ∈ A a
        · rw [ind_pos m, sum_eq_single b (fun y _ hy => ind_neg (Ne.symm hy)) fun c => (c (List.mem_toFinset.2 m)).elim, ind_pos rfl]
        · rw [ind_neg m]; exact (Finset.sum_eq_zero fun y hy => ind_neg fun (e : b = y) => m (e ▸ List.mem_toFinset.1 hy)).symm
      simp only [this, mean_sum, mean_ind_eq, PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup (h a)]
      rw [card_Blk, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    rw [up, sum_insert ha, Nat.cast_add, ENNReal.add_div]
    have := Near.or (p := unif Blk) (A := (· ∈ A a)) (S := (A a).length / 2 ^ 128) ⟨one.le, one.ge.trans le_self_add⟩ ih
    refine (congrArg (Near · _) (mean_congr _ fun b _ => mean_congr _ fun f _ => ind_congr ?_)).mp this
    rw [exists_mem_insert, update_self]
    exact or_congr_right (exists_congr fun j => and_congr_right fun hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj ha)])
/-- The output of a call under the key of a leaf or label, plus that key's string, is the offset. -/
def PadHit (D : Log (V P)) (l : List (P.St × Option (Made P))) (ps : List (Pad P)) : Prop :=
  ∃ z ∈ l.zip ps, ∃ m ∈ z.1.2, ∃ j, z.2 j ∈ (outs D (m.key (.inr j))).map (· + m.δ)
theorem near_pads (D : Log (V P)) (l : List (P.St × Option (Made P))) :
    Near (mean (padLaw P l.length) fun ps => ind (PadHit D l ps)) ((((l.filterMap (·.2)).map (load D)).sum : ℕ) / 2 ^ 128) := by
  induction l with
  | nil => simp [Near, PadHit]
  | cons y l ih =>
    obtain ⟨s, _ | m⟩ := y
    · simpa [padLaw, PadHit] using ih
    · have := (near_pi (fun j : Ends P => (outs D (m.key (.inr j))).map (· + m.δ))
        (fun j => (List.nodup_dedup _).map (add_left_injective _)) univ).or ih
      simp only [List.length_map, mem_univ, true_and] at this
      simp only [List.length_cons, padLaw, mean_bind, mean_map, List.filterMap_cons, List.map_cons, List.sum_cons, Nat.cast_add,
        ENNReal.add_div]
      refine (congrArg (Near · _) (mean_congr _ fun b _ => mean_congr _ fun f _ => ind_congr ?_)).mp this
      simp only [PadHit, List.zip_cons_cons, List.exists_mem_cons_iff, Option.mem_def, Option.some.injEq, exists_eq_left']
theorem padLaw_length (n : ℕ) : ∀ ps ∈ (padLaw P n).support, ps.length = n := by
  induction n with
  | zero => intro ps h; simpa [padLaw] using h
  | succ n ih =>
    intro ps h
    obtain ⟨p, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [List.length_cons, ih q hq]
/-- All guesses of a query, before the list is cut. -/
def allGuesses (l : List (P.St × Option (Made P))) (ps : List (Pad P)) (e : Σ z, V P z) : List (P.St × Blk) :=
  (l.zip ps).flatMap fun z => z.1.2.elim [] fun m => ((padded P).guess m.σ m.π (m.note, z.2) e).map (z.1.1, ·)
theorem guess_eq₂ (u : State P σ) (t : ℕ) (ps) (e : Σ z, V P z) :
    (system₂ P t).guess (withPads (u.sim t) ps) e = (allGuesses u.made ps e).take t := by
  simp only [system₂, Ops.system, State.sim, withPads, allGuesses, List.zipWith_map_left, Outer.fixed, List.filterMap_some]
  congr 1
  generalize u.made = l
  induction l generalizing ps with
  | nil => rfl
  | cons y l ih =>
    rcases ps with _ | ⟨p, ps⟩
    · rfl
    · obtain ⟨s, _ | m⟩ := y
      · exact ih ps
      · exact congrArg (_ ++ ·) (ih ps)
theorem length_zip (l : List (P.St × Option (Made P))) (ps : List (Pad P)) (e) (a : Made P → Prop) [DecidablePred a] (c : ℕ)
    (h : ∀ m ∈ l.filterMap (·.2), ∀ p, ((padded P).guess m.σ m.π (m.note, p) e).length ≤ if a m then c else 0) :
    (allGuesses l ps e).length ≤ c * (l.filterMap (·.2)).countP (a ·) := by
  induction l generalizing ps with
  | nil => simp [allGuesses]
  | cons y l ih =>
    rcases ps with _ | ⟨p, ps⟩
    · simp [allGuesses]
    obtain ⟨s, _ | m⟩ := y
    · exact ih ps h
    · simp only [List.filterMap_cons, List.forall_mem_cons] at h
      have := ih ps h.2; have := h.1 p
      simp only [allGuesses, List.zip_cons_cons, List.flatMap_cons, Option.elim_some, List.length_append, List.length_map,
        List.filterMap_cons, List.countP_cons, mul_add] at *
      by_cases b : a m <;> (simp only [b, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] at *; omega)
theorem end_key (m : Made P) (j : Ends P) : Sum.elim (fun p => m.note.2.2.1 p.1 p.2) m.note.2.2.2 j = m.key (.inr j) := by
  cases j <;> rfl
theorem padded_lo (m : Made P) (p : Pad P) {e : Σ z, V P z} {k x y} (h : cell e = .lo k x y) :
    (padded P).guess m.σ m.π (m.note, p) e =
      m.guesses k x y ++ univ.toList.flatMap fun j => if m.key (.inr j) = k then [y + p j] else [] := by
  rw [← guess_lo m h]
  simp only [← end_key]
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
  · cases h
  · cases f <;> cases h <;> rfl
  · cases f <;> cases h
theorem length_le {u : State P σ} {D} (G : Good u D) (pos : 0 < ν) (few : ¬ Crowded ν u.ms) (ps e) :
    (allGuesses u.made ps e).length ≤ 2 * ν := by
  have zero (h : ∀ (m : Made P) p, (padded P).guess m.σ m.π (m.note, p) e = []) : (allGuesses u.made ps e).length ≤ 2 * ν :=
    (length_zip _ ps e (fun _ => True) 0 fun m _ p => by rw [h]; exact Nat.zero_le _).trans (by omega)
  have lo {k x y} (h : cell e = .lo k x y) : (allGuesses u.made ps e).length ≤ 2 * ν := by
    refine (length_zip _ ps e (fun m => ∃ j, m.key j = k) 2 fun m hm p => ?_).trans
      (Nat.mul_le_mul_left _ (not_lt.1 fun c => few ⟨k, c⟩))
    rw [padded_lo m p h, ← count_key (G.valid m hm).1.keys, Fintype.sum_sum_type, List.length_append, List.length_flatMap,
      sum_map_toList, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Made.guesses, faker, List.length_append, List.length_flatMap, sum_map_toList, Made.key, add_assoc]
    refine add_le_add (sum_le_sum fun p _ => ?_) ?_
    · split <;> simp [*]
    rw [← add_assoc, add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun p _ => ?_) <;> split <;> simp [*]
  rcases e with ⟨z | ⟨k, f, x⟩ | z, v⟩
  · cases z with
    | coins σ' δ =>
      refine (length_zip _ ps _ (fun m' => σ' = m'.σ) 1 fun m' _ p => ?_).trans ?_
      · simp only [padded, faker, List.append_nil]; split <;> simp
      · have : u.ms.countP (fun m' => σ' = m'.σ) ≤ 1 := by
          have nd : (u.ms.map (·.σ)).Nodup := List.pairwise_map.2 (G.beside.imp fun b => b.2.1)
          refine le_trans (le_of_eq ?_) (List.nodup_iff_count_le_one.1 nd σ')
          rw [List.count, List.countP_map]
          exact List.countP_congr fun x _ => by rw [Function.comp_apply, decide_eq_true_eq, beq_iff_eq, eq_comm]
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
    | _ => exact zero fun _ _ => rfl
  · cases f <;> exact lo rfl
  · exact zero fun _ _ => rfl
theorem guessed₂_of_guessed {u : State P σ} {D} (G : Good u D) (pos : 0 < ν) (few : ¬ Crowded ν u.ms) (h : u.Guessed (2 * ν)) {ps}
    (len : ps.length = u.made.length) : u.Guessed₂ (2 * ν) ps := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
  rw [guess_eq] at h
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take h)
  refine ⟨x, hx, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩
  rw [guess_eq₂, List.take_of_length_le (length_le G pos few ps e)]
  rw [← List.map_fst_zip (l₁ := u.made) (l₂ := ps) len.ge] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  refine List.mem_flatMap.2 ⟨z, hz, ?_⟩
  rcases e' : z.1.2 with _ | m <;> rw [e'] at h
  · cases h
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨b, List.mem_append_left _ hb, h⟩
theorem guessed₂_of_hit {u : State P σ} {D} (G : Good u D) (pos : 0 < ν) (few : ¬ Crowded ν u.ms) {ps} (h : PadHit D u.made ps) :
    u.Guessed₂ (2 * ν) ps := by
  obtain ⟨⟨⟨s, _⟩, p⟩, hz, m, rfl, j, h⟩ := h
  obtain ⟨y, hy, h⟩ := List.mem_map.1 h
  obtain ⟨e, he, hy⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hy)
  have hm := (List.of_mem_zip hz).1
  obtain ⟨x, c⟩ : ∃ x, cell e = .lo (m.key (.inr j)) x y := by
    cases c : cell e <;> rw [c] at hy <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at hy
    exact ⟨_, by rw [hy.1, hy.2]⟩
  have a : e ∈ u.asked := G.asked e he (.inl (by
    rcases e with ⟨z | z | ⟨k', f, x'⟩, v⟩
    · cases c
    · exact ⟨z, rfl⟩
    · cases f <;> cases c))
  refine ⟨(m.s, m.w), (G.valid m (List.mem_filterMap.2 ⟨_, hm, rfl⟩)).2, List.mem_flatMap.2 ⟨e, a, ?_⟩⟩
  rw [guess_eq₂, List.take_of_length_le (length_le G pos few ps e)]
  refine List.mem_flatMap.2 ⟨_, hz, List.mem_map.2 ⟨m.δ, ?_, by rw [G.named s m hm]; rfl⟩⟩
  rw [padded_lo m p c]
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, mem_toList.2 (mem_univ j), ?_⟩)
  have h : y + m.δ = p j := h
  rw [if_pos rfl, ← h, ← add_assoc, blk_add_self, zero_add]; exact .head _
theorem last_le₂ (ok : P.Ok) (pos : 0 < ν) {u : State P σ} {D} (G : Good u D) (few : ¬ Crowded ν u.ms) {N n : ℕ} (hN : D.length ≤ N)
    (hn : u.ms.length ≤ n) : loss₂ (2 * ν) u D ≤ (u.ms.map Made.clash).sum + lastErr₂ P ν N n := by
  unfold loss₂
  split
  · exact zero_le
  rw [if_neg G.whole, tsub_le_iff_right]
  by_cases ng : u.Guessed (2 * ν)
  · refine (mean_ind_le_one _ _).trans (le_add_left (le_mean _ fun ps h => ?_))
    exact (ind_pos (guessed₂_of_guessed G pos few ng (padLaw_length _ ps h))).ge
  rw [mean_hiddenAll]
  have inj (m) (hm : m ∈ u.ms) := (G.valid m hm).1.keys
  have us (k) : users u.ms k ≤ ν := not_lt.1 fun c => few ⟨k, c⟩
  refine (mean_ind_mono _ fun xs hx h c => h (apart_of_clean ok pos G few ng (drawAll_fst _ xs hx) c)).trans
    ((clean_le D _ (ν := ν) u.ms [] hn (by simp) inj fun k => by simpa [users] using us k).trans ?_)
  have s (c : ℝ≥0∞) (l : List (Made P)) : (l.map fun m => m.clash + c + (load D m + keys P * ν : ℕ) / 2 ^ 128).sum =
      (l.map Made.clash).sum + ((l.length * (keys P * ν) : ℕ) / 2 ^ 128 + l.length * c) + ((l.map (load D)).sum : ℕ) / 2 ^ 128 := by
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      generalize (2 ^ 128 : ℝ≥0∞) = X
      simp only [div_eq_mul_inv]; push_cast; ring
  have l : (((u.ms.map (load D)).sum : ℕ) : ℝ≥0∞) / 2 ^ 128 ≤ ν * N / 2 ^ 128 :=
    ENNReal.div_le_div_right (by exact_mod_cast (load_le D inj us).trans (Nat.mul_le_mul_left ν hN)) _
  have q := (near_pads D u.made).2.trans (add_le_add (mean_ind_mono _ fun ps _ => guessed₂_of_hit G pos few) (pow_le_pow_left' l 2))
  rw [s, lastErr₂, List.length_map]
  refine (add_le_add (add_le_add_right (add_le_add (b := (ν : ℝ≥0∞) * (n * keys P) / 2 ^ 128) (d := (n : ℝ≥0∞) * (N + 2 * n) / 2 ^ 256)
    (ENNReal.div_le_div_right ?_ _) ?_) _) q).trans_eq (by ac_rfl)
  · have := Nat.mul_le_mul_right (keys P * ν) hn
    exact_mod_cast (by nlinarith : u.ms.length * (keys P * ν) ≤ ν * (n * keys P))
  · rw [mul_div_assoc]
    exact mul_le_mul' (Nat.cast_le.2 hn) (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _)
end Vrf.Vole.Cipher
