import Vrf.Symmetric.Sets.Proof.Clean
import Vrf.Vole.AesHide.Proof.Last2
/-! # The hidden cells fit, but for a right guess or a small chance over the values that are drawn last -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {σ : Type} {ν κ v : ℕ} {ρ : ℝ}

theorem hi_of_cell {e : Σ z, V F z} {h x y} (c : cell e = .hi h x y) : Hi h e.1 := by
  rcases e with ⟨z | ⟨k, f, x⟩ | ⟨k, f, x⟩, y⟩
  · cases c
  · cases f <;> cases c
  · cases f <;> exact ⟨_, by rw [(Cell.hi.inj c).1]⟩
theorem lo_of_cell {e : Σ z, V F z} {k x y} (c : cell e = .lo k x y) : Lo e.1 := by
  rcases e with ⟨z | z | ⟨k', f, x'⟩, v⟩
  · cases c
  · exact ⟨z, rfl⟩
  · cases f <;> cases c
theorem guesses_lo (m : Item F) (p : F.Pads) {e : Σ z, V F z} {k x y} (h : cell e = .lo k x y) : guesses p (plain m.2) e =
    m.2.1.guesses k x y ++ univ.toList.flatMap fun j => if m.2.1.key (.inr j) = k then [y + p ⟨m.1, j⟩] else [] := by
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
  · cases h
  · exact padded_lo m.2.1 (fun j => p ⟨m.1, j⟩) (e := ⟨.inr (.inl (k', f, x')), v⟩) (by cases f <;> cases h <;> rfl)
  · cases f <;> cases h
/-- A listed call names the offset of a proof, whatever the uniform strings are. -/
def Struck (u : State F σ) : Prop := ∃ m ∈ u.ms, ∃ e ∈ u.asked, ∀ p, m.2.1.δ ∈ guesses p (plain m.2) e
section
variable {u : State F σ} {D : Log (V F)} (G : Good u.core D)
include G
theorem listed {e} (he : e ∈ D) (h : Lo e.1 ∨ ∃ σ δ, e.1 = .inl (.coins σ δ)) : e ∈ u.asked := (G.asked e he h).resolve_right nofun
theorem miss_lo (ng : ¬ Struck u) {m} (hm : m ∈ u.ms) {e} (he : e ∈ D) {k x y} (h : cell e = .lo k x y) :
    (∀ j, m.2.1.key j = k → m.2.1.arg j ≠ x) ∧ ∀ p, m.2.1.key (.inl p) = k → m.2.1.node p ≠ y := by
  have no : m.2.1.δ ∉ m.2.1.guesses k x y := fun c =>
    ng ⟨m, hm, e, listed G he (.inl (lo_of_cell h)), fun p => guesses_lo m p h ▸ List.mem_append_left _ c⟩
  exact ⟨fun j a b => no (a ▸ b ▸ arg_mem (G.valid m hm).1 j y), fun p a b => no (a ▸ b ▸ node_mem (G.valid m hm).1 p x)⟩
theorem miss_coins (ng : ¬ Struck u) {m} (hm : m ∈ u.ms) {e} (he : e ∈ D) : e.1 ≠ .inl (.coins m.2.1.σ m.2.1.δ) := fun h => by
  have a := listed G he (.inr ⟨_, _, h⟩)
  obtain ⟨z, v⟩ := e
  obtain rfl : z = _ := h
  exact ng ⟨m, hm, _, a, fun p => by simp [guesses, padded, faker, plain]⟩
end
theorem own_far {m : Item F} (ok : (F.P m.1).Ok) {k r} (inj : Injective m.2.1.key) (c : Injective (m.2.1.coin r)) (h : m.2.1.h ≠ k) :
    (cells m k r).Pairwise Cell.Far := by
  simp only [cells, List.cons_append, List.pairwise_cons, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.pairwise_append, Cell.Far, implies_true, and_true, true_and]
  refine ⟨fun _ _ e => (nomatch e), fun _ _ => h, ⟨pairwise_univ fun i j e _ => ⟨(caddr_inj ok).ne e, c.ne e⟩,
    pairwise_univ fun i j e a => (e (inj a)).elim⟩, pairwise_univ fun i j e a => e ?_⟩
  cases a; rfl
theorem cross_far {x x' : Full F} (b : Beside x.1 x'.1) (a : Ahead x x') (p : Past x.1 x') (h : x.1.2.1.h ≠ x'.2.1) (h' : x.2.1 ≠ x'.1.2.1.h) :
    ∀ c ∈ x.cells, ∀ c' ∈ x'.cells, c.Far c' := by
  simp only [Full.cells, forall_cells, Cell.Far, implies_true, and_true, true_and]
  refine ⟨⟨fun e => b.2.1 (by injection e), fun _ e => (nomatch e)⟩, ⟨b.1, fun _ => h⟩, fun _ => ⟨h', fun _ e => (a.1 e).elim⟩,
    fun j j' e => ⟨b.2.2.1 j j' e, ?_⟩, fun _ => ⟨fun e => (nomatch e), fun _ e => b.1 (by injection e)⟩⟩
  rcases j with q | j
  · rcases j' with q' | j'
    · exact b.2.2.2 q q' e
    · exact ans_inr .. ▸ p q j' e
  · exact ans_inr .. ▸ a.2 j j' e
theorem cell_hash {e : Σ z, V F z} {z v} (h : cell e = .hash z v) : e.1 = .inl z := by
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
  · cases h; rfl
  all_goals cases f <;> cases h
theorem apart_of_clean (ok : ∀ a, (F.P a).Ok) {u : State F σ} {D} (G : Good u.core D) (ng : ¬ Struck u)
    {xs : List (Full F)} (e : xs.map (·.1) = u.ms) (c : Clean D (u.ms.map (·.2.1.h)) [] xs) : Apart D (xs.flatMap Full.cells) := by
  have mem {x} (hx : x ∈ xs) : x.1 ∈ u.ms := e ▸ List.mem_map_of_mem hx
  have ne {x x'} (hx : x ∈ xs) (hx' : x' ∈ xs) : x'.1.2.1.h ≠ x.2.1 := fun a =>
    (c.1 x hx).1.2.1 (List.mem_append_right _ (a ▸ List.mem_map_of_mem (mem hx')))
  refine ⟨List.pairwise_flatMap.2 ⟨fun x hx => own_far (ok _) (G.valid _ (mem hx)).1.keys (c.1 x hx).1.1 (ne hx hx), ?_⟩, fun a ha => ?_⟩
  · have b : xs.Pairwise fun x x' => Beside x.1 x'.1 := List.pairwise_map.1 (e ▸ G.beside)
    exact (b.and c.2).imp_of_mem fun hx hx' h => cross_far h.1 h.2.1 h.2.2 (ne hx' hx) (ne hx hx').symm
  · obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    have o := (c.1 x hx).1
    refine (forall_cells (Q := fun a => ∀ e ∈ D, a.Far (cell e))).2
      ⟨fun d hd => ?_, fun d hd => ?_, fun j d hd => ?_, fun j d hd => ?_, fun i d hd => ?_⟩ a ha <;>
      cases hc : cell d <;> simp only [Cell.Far]
    · exact fun a => miss_coins G ng (mem hx) hd (a ▸ cell_hash hc)
    · exact fun a => (G.clear _ (mem hx) d hd).1 (hi_of_cell (a ▸ hc))
    · rcases d with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
      · cases hc
      all_goals cases f <;> cases hc
    · exact fun a => (o.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, by rw [hc, a]⟩))).elim
    · rcases d with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
      · cases hc
      all_goals cases f <;> cases hc
    · intro a
      have := miss_lo G ng (mem hx) hd hc
      refine ⟨this.1 j a, ?_⟩
      rcases j with q | j
      · exact this.2 q a
      · rw [ans_inr]
        exact fun b => o.2.2 j (List.mem_dedup.2 (List.mem_filterMap.2 ⟨d, hd, by rw [hc]; simp [a, b]⟩))
    · exact fun a => (G.clear _ (mem hx) d hd).2 i (a ▸ cell_hash hc)

/-! ## Guesses at uniform strings -/
def every (u : State F σ) (ps : List F.Pads) (e : Σ z, V F z) : List (F.St × Blk) :=
  (u.made.zip ps).flatMap fun y => y.1.2.flatMap fun x => x.2.elim [] fun m => (guesses y.2 (plain m) e).map (y.1.1, ·)
theorem guess_eq (u : State F σ) (t ps e) : (F.system t).guess (u.sim, ps) e = (every u ps e).take t := by
  simp only [system, State.sim, every, List.zip_map_left, List.flatMap_map, Lot.batch, Prod.map, id]
  congr 2; funext y; congr 1; funext x; cases x.2 <;> rfl
theorem length_every (u : State F σ) (ps e) (a : Item F → Prop) [DecidablePred a] (c : ℕ)
    (h : ∀ m ∈ u.ms, ∀ p, (guesses p (plain m.2) e).length ≤ if a m then c else 0) : (every u ps e).length ≤ c * u.ms.countP (a ·) := by
  have one (s : F.St) (p) (l : Lot F) (h : ∀ m ∈ l.items, (guesses p (plain m.2) e).length ≤ if a m then c else 0) :
      (l.flatMap fun x => x.2.elim [] fun m => (guesses p (plain m) e).map (s, ·)).length ≤ c * l.items.countP (a ·) := by
    induction l with
    | nil => simp
    | cons y l ih =>
      obtain ⟨b, _ | m⟩ := y
      · exact ih h
      · have e' : Lot.items (⟨b, some m⟩ :: l) = Lot.items l ++ [⟨b, m⟩] := List.reverse_cons
        rw [e', List.forall_mem_append, List.forall_mem_singleton] at h
        have := ih h.1; have := h.2
        simp only [e', List.flatMap_cons, Option.elim_some, List.length_append, List.length_map, List.countP_append, List.countP_singleton, mul_add]
        by_cases q : a ⟨b, m⟩ <;> (simp only [q, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] at *; omega)
  unfold every State.ms at *
  generalize u.made = l at *
  induction l generalizing ps with
  | nil => simp
  | cons y l ih =>
    rcases ps with _ | ⟨p, ps⟩
    · simp
    rw [List.flatMap_cons, List.forall_mem_append] at h
    have := ih ps h.2; have := one y.1 p y.2 fun m hm => h.1 m hm p
    simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.countP_append, mul_add]; omega
section
variable {u : State F σ} {D : Log (V F)} (f : Fine u D) (pos : 0 < ν) (few : ¬ Crowded ν u.ms)
include f pos few
theorem length_le (ps e) : (every u ps e).length ≤ 2 * ν := by
  have G := f.good
  have zero (h : ∀ (m : Item F) p, guesses p (plain m.2) e = []) : (every u ps e).length ≤ 2 * ν :=
    (length_every _ ps e (fun _ => True) 0 fun m _ p => by rw [h]; exact Nat.zero_le _).trans (by omega)
  have lo {k x y} (h : cell e = .lo k x y) : (every u ps e).length ≤ 2 * ν := by
    refine (length_every _ ps e (fun m => ∃ j, m.2.1.key j = k) 2 fun m hm p => ?_).trans
      (Nat.mul_le_mul_left _ (not_lt.1 fun c => few ⟨k, c⟩))
    rw [guesses_lo m p h, ← count_key (G.valid m hm).1.keys, Fintype.sum_sum_type, List.length_append, List.length_flatMap,
      sum_map_toList, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Made.guesses, faker, List.length_append, List.length_flatMap, sum_map_toList, Made.key, add_assoc]
    refine add_le_add (sum_le_sum fun p _ => ?_) ?_
    · split <;> simp [*]
    rw [← add_assoc, add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun p _ => ?_) <;> split <;> simp [*]
  rcases e with ⟨z | ⟨k, f, x⟩ | z, v⟩
  · cases z with
    | coins σ' δ =>
      refine (length_every _ ps _ (fun m' => σ' = m'.2.1.σ) 1 fun m' _ p => ?_).trans ?_
      · simp only [guesses, padded, faker, plain, List.append_nil]; split <;> simp
      · have : u.ms.countP (fun m' => σ' = m'.2.1.σ) ≤ 1 := by
          have nd : (u.ms.map (·.2.1.σ)).Nodup := List.pairwise_map.2 (G.beside.imp fun b => b.2.1)
          refine le_trans (le_of_eq ?_) (List.nodup_iff_count_le_one.1 nd σ')
          rw [List.count, List.countP_map]
          exact List.countP_congr fun x _ => by rw [Function.comp_apply, decide_eq_true_eq, beq_iff_eq, eq_comm]
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
    | _ => exact zero fun _ _ => rfl
  · cases f <;> exact lo rfl
  · exact zero fun _ _ => rfl
theorem guessed_of {ps z} (hz : z ∈ u.made.zip ps) {m} (hm : m ∈ z.1.2.items) {e} (he : e ∈ u.asked)
    (h : m.2.1.δ ∈ guesses z.2 (plain m.2) e) : u.Guessed (2 * ν) ps := by
  have a := (List.of_mem_zip hz).1
  refine ⟨(m.2.1.s, m.2.1.w), (f.good.valid m (List.mem_flatMap.2 ⟨_, a, hm⟩)).2, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩
  rw [guess_eq, List.take_of_length_le (length_le f pos few ps e)]
  exact List.mem_flatMap.2 ⟨z, hz, List.mem_flatMap.2 ⟨_, mem_items.1 hm, List.mem_map.2 ⟨_, h, by rw [(f.named _ a).2 m hm]; rfl⟩⟩⟩
end
theorem padLaw_length (n : ℕ) : ∀ ps ∈ (padLaw F n).support, ps.length = n := by
  induction n with
  | zero => intro ps h; simpa [padLaw] using h
  | succ n ih =>
    intro ps h
    obtain ⟨p, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [List.length_cons, ih q hq]
def PadHit (D : Log (V F)) (l : List (F.St × Lot F)) (ps : List F.Pads) : Prop :=
  ∃ z ∈ l.zip ps, ∃ m ∈ z.1.2.items, ∃ j, z.2 ⟨m.1, j⟩ ∈ (outs D (m.2.1.key (.inr j))).map (· + m.2.1.δ)
theorem near_lot (D : Log (V F)) {l : Lot F} (h : l.map (·.1) = univ.toList) : Cipher.Near (mean (unif F.Pads) fun p =>
    ind (∃ m ∈ l.items, ∃ j, p ⟨m.1, j⟩ ∈ (outs D (m.2.1.key (.inr j))).map (· + m.2.1.δ))) (((l.items.map (load D)).sum : ℕ) / 2 ^ 128) := by
  have nd : l.NodupKeys := by rw [List.NodupKeys, List.keys, show l.map Sigma.fst = _ from h]; exact nodup_toList _
  let f (a : F.I) := (l.dlookup a).join
  have e : l = univ.toList.map fun a => ⟨a, f a⟩ := by
    rw [← h, List.map_map]
    refine (List.map_id l).symm.trans (List.map_congr_left fun y hy => ?_)
    simp only [f, comp, Option.mem_def.1 (List.mem_dlookup nd hy), Option.join_some, id]
  have := near_pi (fun j : Σ a, Ends (F.P a) => (f j.1).elim [] fun m => (outs D (m.1.key (.inr j.2))).map (· + m.1.δ))
    (fun j => by cases f j.1; exacts [List.nodup_nil, (List.nodup_dedup _).map (add_left_injective _)]) univ
  convert this using 4
  · refine ⟨fun ⟨m, hm, j, c⟩ => ⟨⟨m.1, j⟩, mem_univ _, ?_⟩, fun ⟨⟨a, j⟩, _, c⟩ => ?_⟩
    · rwa [show f m.1 = some m.2 by simp only [f, Option.mem_def.1 (List.mem_dlookup nd (mem_items.1 hm)), Option.join_some]]
    · cases q : f a <;> rw [q] at c
      · cases c
      exact ⟨⟨a, _⟩, mem_items.2 (e ▸ List.mem_map.2 ⟨a, mem_toList.2 (mem_univ a), by rw [q]⟩), j, c⟩
  · rw [Fintype.sum_sigma, ← sum_map_toList, e, Lot.items, List.map_reverse, List.sum_reverse]
    generalize (univ : Finset F.I).toList = L
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, List.filterMap_cons, List.sum_cons, ← ih]; cases f a <;> simp [load]
theorem near_pads (D : Log (V F)) (l : List (F.St × Lot F)) (h : ∀ y ∈ l, y.2.map (·.1) = univ.toList) :
    Cipher.Near (mean (padLaw F l.length) fun ps => ind (PadHit D l ps)) ((((l.flatMap (·.2.items)).map (load D)).sum : ℕ) / 2 ^ 128) := by
  induction l with
  | nil => simp [Cipher.Near, PadHit]
  | cons y l ih =>
    have := (near_lot D (h y (.head _))).or (ih fun y hy => h y (.tail _ hy))
    simp only [List.length_cons, mean_padLaw, List.flatMap_cons, List.map_append, List.sum_append, Nat.cast_add, ENNReal.add_div]
    refine (congrArg (Cipher.Near · _) (mean_congr _ fun b _ => mean_congr _ fun f _ => ind_congr ?_)).mp this
    simp only [PadHit, List.zip_cons_cons, List.exists_mem_cons_iff]
def lastErr (κ ν N n : ℕ) : ℝ≥0∞ := ν * (n * κ) / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 + n * (N + 2 * n) / 2 ^ 256
theorem last_le (ok : F.Ok κ v ρ) (pos : 0 < ν) {u : State F σ} {D} (f : Fine u D) (few : ¬ Crowded ν u.ms) {N n : ℕ} (hN : D.length ≤ N)
    (hn : u.ms.length ≤ n) : loss (2 * ν) u D ≤ (u.ms.map (·.2.1.clash)).sum + lastErr κ ν N n := by
  have G := f.good
  unfold loss
  split
  · exact zero_le
  rw [if_neg f.whole, tsub_le_iff_right]
  by_cases ng : Struck u
  · refine (mean_ind_le_one _ _).trans (le_add_left (le_mean _ fun ps h => (ind_pos ?_).ge))
    obtain ⟨m, hm, e, he, c⟩ := ng
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 hm
    rw [← List.map_fst_zip (l₁ := u.made) (l₂ := ps) (padLaw_length _ ps h).ge] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact guessed_of f pos few hz hm he (c _)
  rw [mean_hiddenAll]
  have inj (m) (hm : m ∈ u.ms) := (G.valid m hm).1.keys
  have us (k) : users u.ms k ≤ ν := not_lt.1 fun c => few ⟨k, c⟩
  refine (mean_ind_mono _ fun xs hx h c => h (apart_of_clean ok.ok G ng (drawAll_fst _ xs hx) c)).trans
    ((clean_le D _ ok.keys (ν := ν) u.ms [] hn (by simp) inj fun k => by simpa [users] using us k).trans ?_)
  have s (c : ℝ≥0∞) (l : List (Item F)) : (l.map fun m => m.2.1.clash + c + (load D m + κ * ν : ℕ) / 2 ^ 128).sum =
      (l.map (·.2.1.clash)).sum + ((l.length * (κ * ν) : ℕ) / 2 ^ 128 + l.length * c) + ((l.map (load D)).sum : ℕ) / 2 ^ 128 := by
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      generalize (2 ^ 128 : ℝ≥0∞) = X
      simp only [div_eq_mul_inv]; push_cast; ring
  have l : (((u.ms.map (load D)).sum : ℕ) : ℝ≥0∞) / 2 ^ 128 ≤ ν * N / 2 ^ 128 :=
    ENNReal.div_le_div_right (by exact_mod_cast (load_le D inj us).trans (Nat.mul_le_mul_left ν hN)) _
  have hit (ps) (h : PadHit D u.made ps) : u.Guessed (2 * ν) ps := by
    obtain ⟨z, hz, m, hm, j, h⟩ := h
    obtain ⟨y, hy, h⟩ := List.mem_map.1 h
    obtain ⟨e, he, hy⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hy)
    obtain ⟨x, c⟩ : ∃ x, cell e = .lo (m.2.1.key (.inr j)) x y := by
      cases c : cell e <;> rw [c] at hy <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at hy
      exact ⟨_, by rw [hy.1, hy.2]⟩
    refine guessed_of f pos few hz hm (listed G he (.inl (lo_of_cell c))) ?_
    rw [guesses_lo m _ c]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, mem_toList.2 (mem_univ j), ?_⟩)
    rw [if_pos rfl, ← h, ← add_assoc, blk_add_self, zero_add]; exact .head _
  have q := (near_pads D u.made fun y hy => (f.named y hy).1).2.trans (add_le_add (mean_ind_mono _ fun ps _ => hit ps) (pow_le_pow_left' l 2))
  rw [s, lastErr, List.length_map]
  refine (add_le_add (add_le_add_right (add_le_add (b := (ν : ℝ≥0∞) * (n * κ) / 2 ^ 128) (d := (n : ℝ≥0∞) * (N + 2 * n) / 2 ^ 256)
    (ENNReal.div_le_div_right ?_ _) ?_) _) q).trans_eq (by ac_rfl)
  · have := Nat.mul_le_mul_right (κ * ν) hn
    exact_mod_cast (by nlinarith : u.ms.length * (κ * ν) ≤ ν * (n * κ))
  · rw [mul_div_assoc]
    exact mul_le_mul' (Nat.cast_le.2 hn) (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _)
end Vrf.Symmetric.Sets
