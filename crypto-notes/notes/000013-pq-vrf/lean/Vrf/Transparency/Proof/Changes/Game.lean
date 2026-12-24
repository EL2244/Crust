import Vrf.Transparency.Proof.Changes.Grows
import Vrf.Transparency.Proof.Histories.Known
import Vrf.Transparency.Proof.Sums
/-! # Theorem 3 with marks as a game, and the two tests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Game Classical Common Vrf.Nizk Vrf.Core Alternating ENNReal
variable {X Key S F Sh Ch C Sd A P K Z G N O Br : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
  {c : Cipher Key F Sh} {t : Test Ch F Sh} {H : Hash X S F C Sd} {ρ : Rule F C A}
theorem rows_length {g g' : Gen S F Sh C A} (h : g'.carried.length = g.anchors.length) (k k' : Key) :
    (rows c H ρ k k' (closing g g')).flatten.length ≤ 2 * g.entries.length := by
  have len := taken_length (c := c) (H := H) (g := ρ.left g g') (k := k) (k' := k') (h.trans (congrArg _ left_anchors.symm))
  have := (left_sub (ρ := ρ) (g := g) (g' := g')).length_le
  rw [rows_perm.length_eq, List.length_append, ← len]
  simp only [given, Anchored.given, List.length_map]; omega
theorem mean_le_of_mass {β : Type} {p : PMF β} {B : β → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (h : mass p {b | B b} ≤ ε) :
    mean p (fun b => ind (B b)) ≤ .ofReal ε := by
  rw [mean_ind]
  exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) h0).2 h
theorem challenged_calls {o : (G ⊕ Closing S F C A) ⊕ Z → Bool} {k j : ℕ} (f : O → Fork X Key S F Sh Ch C A P n)
    {B : World (Others R S F Ch C A Sd) V O} (h : Law.Calls o B k) (hj : ∀ x, (o (.inl (.inr x))).toNat ≤ j) :
    Law.Calls o (challenged f B) (k + n * j) :=
  Hop.calls_add h fun _ => Law.calls_map.2 (Hop.calls_each fun _ => Hop.calls_call _ (hj _))
variable [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd] {know : A → P × P} {links : ℕ} {ε : ℝ}
theorem fooled_le (h0 : 0 ≤ ε) (hs : t.Sound links ε) (x : Closing S F C A) (ws : List (Key × Key)) :
    mean (unif (Ch × Sd)) (fun v => ind (∃ w w', ws = [w, w'] ∧ (rows c H ρ w.1 w'.1 x).flatten.length ≤ links ∧
      t.Fooled (rows c H ρ w.1 w'.1 x) v.1)) ≤ .ofReal ε := by
  by_cases q : ∃ w w', ws = [w, w'] ∧ (rows c H ρ w.1 w'.1 x).flatten.length ≤ links
  · obtain ⟨w, w', rfl, sz⟩ := q
    rw [mean_unif_prod]
    exact (mean_mono _ fun γ _ => mean_le _ fun _ _ => ind_mono fun ⟨_, _, e, r⟩ => by cases e; exact r.2).trans
      (mean_le_of_mass h0 (hs _ sz))
  · exact (mean_le _ fun _ _ => (ind_neg fun ⟨w, w', e, r, _⟩ => q ⟨w, w', e, r⟩).le).trans zero_le
theorem bound (h0 : 0 ≤ ε) (hs : t.Sound links ε) {f : O → Fork X Key S F Sh Ch C A P n} {win suspects} {holds : Br → Prop}
    (h : ∀ o (w : Proved c t S) ks γ, w.old.keys ⊆ ks → win o w.shown γ → Passes H ρ w.shown (f o).g γ (f o).top ∧
      ((∀ i : Fin n, ∃ k k', Has c H ks ((f o).g i.castSucc).pk k ∧ Has c H ks ((f o).g i.succ).pk k' ∧
        ¬ t.Fooled (rows c H ρ k k' ((f o).closing i)) (γ i).1) → ∃ b ∈ suspects o ks, holds b)) :
    Bound c t H know links ε f win suspects holds := by
  intro K Z G V R Γ E ν q' B hq
  have hq' := challenged_calls (j := 1) f hq fun _ => Bool.toNat_le _
  rw [mul_one] at hq'
  refine ⟨fun g0 hv => ?_, early_costs _ (fun _ => le_rfl) (fun _ => rfl) hq'
    (fun _ h => by simpa using challenged_calls (j := 0) f h fun _ => le_rfl)
    (fun _ h => Hop.leaves_bind h fun _ l => Hop.leaves_map _ fun _ => l)
    fun _ _ h => by simpa using challenged_calls (j := 1) f h fun _ => Bool.toNat_le _⟩
  refine (wins_early _ E g0 hv h0 (fooled_le (c := c) (H := H) (ρ := ρ) h0 hs) (fun _ => rfl) hq'
    (seen := fun r x γ => ∃ i, (f r.1).closing i = x ∧ r.2 i = γ) ?_ fun r w ks e sub ⟨sm, kn, wn⟩ g => ?_).trans_eq (by push_cast; rfl)
  · simp only [challenged, serve_seq, serve_map]
    refine Hop.leaves_bind (Hop.leaves_true _) fun o _ => leaves_map_iff.2 (leaves_mono (each_asked _ n _ _) fun v h => ?_)
    rintro _ _ ⟨i, rfl, rfl⟩; exact h.2 i
  have mono {l : List (Key × Key)} (s : l ⊆ ks) : keys l ⊆ keys ks := fun _ m =>
    let ⟨a, b, d⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨a, s b, d⟩
  obtain ⟨p, h⟩ := h r.1 w (keys ks) r.2 (old_keys w ▸ mono sub) ((show Proved.shown c t w = _ from e) ▸ wn)
  refine h fun i => ?_
  obtain ⟨v, e1, e2, nb⟩ := g _ _ ⟨i, rfl, rfl⟩ (kn i)
  obtain _ | ⟨⟨⟨s, k⟩, r1⟩, _ | ⟨⟨⟨s', k'⟩, r2⟩, _ | _⟩⟩ := v <;> simp only [pok, List.map, List.cons.injEq, reduceCtorEq, and_false] at e1
  obtain ⟨rfl, rfl, -⟩ := e1
  exact ⟨k.1, k'.1, ⟨mono e2 (by simp [keys]), r1.1.1⟩, ⟨mono e2 (by simp [keys]), r2.1.1⟩, fun u =>
    nb ⟨k, k', rfl, (rows_length (p.closed i).2.2.count _ _).trans (sm _), u⟩⟩
omit [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd]
theorem Reads.mono {st} {shown : List (Says S F Sh Ch)} {p : Pk S F} {look look' : F → Option F → Prop} {x : X} {a : Answer Key S F C}
    (h : Reads c H ρ st shown p look x a) (i : ∀ y v, look y v → look' y v) : Reads c H ρ st shown p look' x a ∧ ∃ y, look y none := by
  cases a with
  | absent y => exact ⟨⟨h.1, h.2.1, i _ _ h.2.2⟩, _, h.2.2⟩
  | present y d chain past =>
    obtain ⟨u, a0, o, l, a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨⟨u, a0, o, l, a1, a2, a3, a4, fun b m => i _ _ (a5 b m), i _ _ a6⟩, _, a6⟩
theorem rooted_accepts {T : Merkle.Tree (Pk S F) F F N} (ap : T.Apart) {g : Gen S F Sh C A} (nd : (g.entries.map (·.1)).Nodup) {e : ℕ}
    (le : g.start ≤ e) {st p πs} {shown : List (Says S F Sh Ch)} {x : X} {a : Answer Key S F C}
    (h : Reads c H ρ st shown p (T.Shows (T.root g.pk (g.leaves H e)) p πs) x a)
    (nb : ∀ b ∈ T.against g.pk (g.leaves H e) p πs, ¬ T.Holds b) : p = g.pk ∧ Accepts c H ρ st shown g e x a := by
  have b := fun y v s => Merkle.binds_proof _ _ _ _ T g.pk p _ πs y v ap (leaves_nodup nd e) s nb
  obtain ⟨r, y, s⟩ := h.mono fun y v s => ((b y v s).2.trans (find_leaves g e y)).symm
  obtain rfl := (b y _ s).1
  exact ⟨rfl, le, r⟩
theorem Rooted.reduce {T : Merkle.Tree (Pk S F) F F N} (ap : T.Apart) {o : Rooted X Key S F Sh Ch C A P N n} {shown} {γ : Fin n → Ch × Sd}
    {ks} (p : o.Passes c H ρ T shown γ) (nb : ∀ b ∈ o.suspects c H ρ T ks, ¬ Sum.elim (·.Holds c H) T.Holds b) :
    o.toFork.Passes c H ρ shown γ ∧ (∀ b ∈ o.toFork.suspects c H ρ ks, ¬ b.Holds c H) ∧ (o.toFork.Agrees c H ρ → o.Agrees c H ρ) := by
  obtain ⟨p, rt, le, le', du, du', r, r'⟩ := p
  have nd (j : Fin (n + 1)) : ((o.g j).entries.map (·.1)).Nodup := by
    induction j using Fin.lastCases with
    | last => exact p.last.distinct
    | cast i => exact (p.closed i).2.1.distinct
  simp only [Rooted.suspects, List.forall_mem_append, List.forall_mem_map, Sum.elim_inl, Sum.elim_inr] at nb
  rw [rt _ _ du (le.trans le')] at r
  rw [rt _ _ du' le'] at r'
  obtain ⟨e1, a⟩ := rooted_accepts ap (nd _) du.1 r nb.2.1
  obtain ⟨e2, a'⟩ := rooted_accepts ap (nd _) du'.1 r' nb.2.2
  exact ⟨⟨p, le, le', du, du', a, a'⟩, nb.1, fun h => by unfold Rooted.Agrees; rw [e1, e2]; exact h⟩
theorem theorem3_proof : Theorem3 := by
  intro X Key S F Sh Ch C Sd A _ _ _ _ _ _ c t H ρ links ε ⟨_, h2⟩ h0 hs P know n
  refine ⟨bound h0 hs fun o w ks γ sub ⟨p, na⟩ => ⟨p.1, fun g => by_contra fun no => na
    (Fork.agrees p (Fork.unbroken h2 p sub (fun b m h => no ⟨b, m, h⟩) fun i _ _ _ _ => g i))⟩,
    fun N T ap => bound h0 hs fun o w ks γ sub ⟨p, na⟩ => ⟨p.1, fun g => by_contra fun no => na ?_⟩⟩
  obtain ⟨p, nb, h⟩ := Rooted.reduce ap p fun b m h => no ⟨b, m, h⟩
  exact h (Fork.agrees p (Fork.unbroken h2 p sub nb fun i _ _ _ _ => g i))

/-! ## The tests -/
section Tests
variable {F Sh Ch : Type} [AddCommGroup Sh]
def odds (rows : List (List (Link F))) : Finset (Link F) := rows.flatten.toFinset.filter fun z => Odd (rows.flatten.count z)
theorem odds_card (rows : List (List (Link F))) : (odds rows).card ≤ rows.flatten.length :=
  (Finset.card_filter_le ..).trans (List.toFinset_card_le _)
theorem odds_nonempty {rows : List (List (Link F))} (h : ∃ z, Odd (rows.flatten.count z)) : (odds rows).Nonempty :=
  let ⟨z, h⟩ := h
  ⟨z, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.count_pos_iff.1 h.pos), h⟩⟩
theorem sum_rows (h2 : ∀ s : Sh, s + s = 0) {f : Link F → Sh} {rows : List (List (Link F))} {s : List Sh}
    (h : List.Forall₂ (fun l s => s = (l.map f).sum) rows s) : ∑ z ∈ odds rows, f z = s.sum := by
  rw [odds, sum_odd h2]
  induction h with
  | nil => rfl
  | cons e _ ih => simp [← ih, e]
theorem sums_serve_proof : SumsServe := by
  intro F Sh Ch _ _ _ G n ε h2 h0 hs rows len
  by_cases q : ∃ z, Odd (rows.flatten.count z)
  · refine le_trans ?_ (hs _ (odds_nonempty q) ((odds_card _).trans len))
    rw [Ideal.mass_eq, Ideal.mass_eq]
    exact toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun γ _ => ind_mono fun ⟨_, s, r, z⟩ => (sum_rows h2 r).trans z)
  · simpa [Test.Fooled, q, mass] using h0
end Tests
section Inverse
variable {F W : Type} [AddCommGroup F] [Module (ZMod 2) F] [Field W] [Algebra (ZMod 2) W]
/-- The first link of each row with two links. -/
def firsts (rows : List (List (Link F))) : List (Link F) := rows.filterMap fun | [l, _] => some l | _ => none
theorem firsts_length (rows : List (List (Link F))) : 2 * (firsts rows).length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp [firsts]
  | cons r rows ih =>
    simp only [firsts, List.filterMap_cons, List.flatten_cons, List.length_append] at ih ⊢
    split <;> rename_i q
    · omega
    · split at q
      · simp only [List.length_cons, List.length_nil]; omega
      · cases q
theorem inverse_row {γ l s} (h : inverse F W γ l s) (nz : ∀ a b, l = [a, b] → γ.1 a + γ.2 ≠ 0) : s = (l.map fun z => (γ.1 z + γ.2)⁻¹).sum := by
  match l, h with
  | [a], h => simpa using eq_inv_of_mul_eq_one_left h
  | [a, b], h =>
    have na := nz a b rfl
    have h : s * ((γ.1 a + γ.2) * (γ.1 b + γ.2)) = (γ.1 a + γ.2) + (γ.1 b + γ.2) := h
    have nb : γ.1 b + γ.2 ≠ 0 := fun z => na (by simpa [z] using h.symm)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
    field_simp; linear_combination h
theorem inverse_rows {γ rows s} (r : List.Forall₂ (inverse F W γ) rows s) (nz : ∀ z ∈ firsts rows, γ.1 z + γ.2 ≠ 0) :
    List.Forall₂ (fun l s => s = (l.map fun z => (γ.1 z + γ.2)⁻¹).sum) rows s := by
  induction r with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons (inverse_row e fun a b q => nz a (by simp [firsts, q])) (ih fun z m => nz z (by
      simp only [firsts, List.filterMap_cons]; split; exacts [m, .tail _ m]))
theorem two_zero (s : W) : s + s = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
variable [Fintype W] [Fintype (Link F →ₗ[ZMod 2] W)]
theorem inverse_sound (n : ℕ) (pos : 0 < n) : (inverse F W).Sound n ((3 * n - 2 + n / 2) / Fintype.card W) := by
  intro rows len
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast pos
  by_cases q : ∃ z, Odd (rows.flatten.count z); swap
  · simp only [Test.Fooled, q, false_and, mass, Set.ofPred_false, MeasureTheory.measure_empty, toReal_zero]
    exact div_nonneg (by linarith) (by positivity)
  have a := (Ideal.inverseSums (Link F) W (odds rows) n (odds_nonempty q) ((odds_card _).trans len)).1
  have b : mean (unif ((Link F →ₗ[ZMod 2] W) × W)) (fun γ => ind (∃ z ∈ (firsts rows).toFinset, γ.1 z + γ.2 = 0)) ≤
      .ofReal (n / 2 / Fintype.card W) := by
    refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / Fintype.card W) fun z _ => ?_).trans ?_)
    · rw [mean_unif_prod]
      exact mean_le _ fun M _ => mean_unif_set {b | M z + b = 0} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
        add_left_cancel (ha.trans (Eq.symm hb)))
    · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, nsmul_eq_mul, ← mul_div_assoc]
      refine ENNReal.div_le_div_right ?_ _
      rw [Nat.cast_one, mul_one, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (List.toFinset_card_le (firsts rows))
      have := firsts_length rows
      have : 2 * (firsts rows).toFinset.card ≤ n := by omega
      have : (2 : ℝ) * (firsts rows).toFinset.card ≤ n := by exact_mod_cast this
      linarith
  have c0 : (0 : ℝ) ≤ (3 * n - 2) / Fintype.card W := div_nonneg (by linarith) (by positivity)
  rw [Ideal.mass_eq, add_div]
  refine toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add c0 (by positivity)]
  refine le_trans ?_ (add_le_add (mean_le_of_mass c0 a) b)
  rw [← mean_add]
  refine mean_mono _ fun γ _ => (ind_mono fun ⟨_, s, r, z⟩ => ?_).trans (ind_or_le ..)
  refine (Classical.em _).symm.imp (fun nz => (sum_rows two_zero ?_).trans z) id
  exact inverse_rows r (by simpa using nz)
end Inverse
theorem inverse_proof : Inverse := by
  intro F W _ _ _ _ _ _
  refine ⟨fun γ l s len nz => ⟨fun h => inverse_row h fun a b q => nz a (by simp [q]), fun h => ?_⟩, inverse_sound,
    fun hW hF X Key S C Sd A _ _ c H ρ => theorem3_proof _ _ _ _ _ _ _ _ _ c _ H ρ _ _ ⟨hF, two_zero⟩ (by positivity) fun rows len =>
      (inverse_sound _ (by positivity) rows len).trans (by rw [hW]; norm_num)⟩
  obtain rfl : s = _ := h
  match l, len with
  | [a], _ => simpa [inverse] using inv_mul_cancel₀ (nz a (by simp))
  | [a, b], _ =>
    have := nz a (by simp); have := nz b (by simp)
    simp only [inverse, List.map, List.sum_cons, List.sum_nil, add_zero]; field_simp; ring
end Vrf.Transparency.Anchored.Changed
