import Vrf.Transparency.Proof.Histories.Grows
import Vrf.Transparency.Proof.Histories.Finder
import Vrf.Transparency.Proof.Histories.Merkle
import Vrf.Transparency.Statement.Rooted
/-! # Theorem 3 as a game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Game Classical Common Vrf.Nizk Vrf.Core Alternating ENNReal
variable {X Key S F Sh C Sd A P K Z G N O : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
  {c : Cipher Key F Sh} {H : Hash X S F C Sd}
def size (x : Closing S F C A) : ℕ := x.2.2.1.length + (x.2.2.1.filter (·.2.kind = .update)).length + x.2.2.2.1.length
theorem card_oddLinks (k k' : Key) (x : Closing S F C A) : (oddLinks c H k k' x).card ≤ size x :=
  (Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans_eq (by simp [size, add_assoc]))
theorem size_closing {g g' : Gen S F Sh C A} (h : g'.carried.length = g.anchors.length) : size (closing g g') = 2 * g.entries.length := by
  have := List.length_eq_length_filter_add (l := g.entries) (fun a => decide (a.2.kind = .update))
  simp only [size, closing, List.length_map, h, Gen.anchors, ne_eq, decide_not]; omega
variable [Fintype F] [Fintype Sd] [Nonempty Sd] {links m : ℕ} {εs : ℝ}
theorem cancels_le (h0 : 0 ≤ εs) (hs : c.Sums links εs) (hm : c.Few m) (x : Closing S F C A) :
    mean (unif ((Fin 4 → F) × Sd)) (fun v => ind (size x ≤ links ∧ Cancels c H x v.1)) ≤ .ofReal (m ^ 2 * εs) := by
  by_cases sz : size x ≤ links; swap
  · simp [sz, ind]
  have f1 := Set.finite_of_encard_le_coe (hm (H.pub x.1).h (H.pub x.1).c)
  have f2 := Set.finite_of_encard_le_coe (hm (H.pub x.2.1).h (H.pub x.2.1).c)
  have c1 : f1.toFinset.card ≤ m := by exact_mod_cast f1.encard_eq_coe_toFinset_card ▸ hm _ _
  have c2 : f2.toFinset.card ≤ m := by exact_mod_cast f2.encard_eq_coe_toFinset_card ▸ hm _ _
  rw [mean_unif_prod]
  refine (mean_mono _ (g' := fun γ => ind (∃ k ∈ f1.toFinset ×ˢ f2.toFinset, (oddLinks c H k.1 k.2 x).Nonempty ∧
    ∑ l ∈ oddLinks c H k.1 k.2 x, c.G γ l = 0)) fun γ _ => mean_le _ fun _ _ => ind_mono fun ⟨_, k, k', o, o', r⟩ =>
      ⟨(k, k'), by simpa using ⟨o, o'⟩, r⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal εs) fun k _ => ?_).trans ?_
  · by_cases ne : (oddLinks c H k.1 k.2 x).Nonempty
    · simp only [ne, true_and]
      rw [mean_ind]
      exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) h0).2
        (hs _ ne ((card_oddLinks ..).trans sz))
    · simp [ne, ind]
  · rw [ENNReal.ofReal_mul (by positivity), nsmul_eq_mul, Finset.card_product]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, sq]
    exact_mod_cast Nat.mul_le_mul c1 c2
theorem challenged_calls {o : (G ⊕ Closing S F C A) ⊕ Z → Bool} {k j : ℕ} (f : O → Fork X Key S F Sh C A P n)
    {B : World (Others R S F C A Sd) V O} (h : Law.Calls o B k) (hj : ∀ x, (o (.inl (.inr x))).toNat ≤ j) :
    Law.Calls o (challenged f B) (k + n * j) :=
  Hop.calls_add h fun _ => Law.calls_map.2 (Hop.calls_each fun _ => Hop.calls_call _ (hj _))
theorem challenged_costs {Br : Type} (Γ : System (c.rel (S := S)) V P K) (f : O → Fork X Key S F Sh C A P n)
    (B : World (Others R S F C A Sd) V O) (sus) (holds : Br → Prop) :
    FinderCosts Γ B (fun o => (f o).proofs.length) 0 (extractor (challenged f B) (fun r => (f r.1).proofs) : Trier _ V _ _ P K _)
      (Transparency.finder Γ (challenged f B) (fun r => (f r.1).proofs) sus holds) n :=
  costs (fun _ h => by simpa using challenged_calls (j := 0) f h fun _ => le_rfl)
    (fun _ h => Hop.leaves_bind h fun _ l => Hop.leaves_map _ fun _ => l)
    fun _ _ h => by simpa using challenged_calls (j := 1) f h fun _ => Bool.toNat_le _
theorem challenged_rare (h0 : 0 ≤ εs) (hs : c.Sums links εs) (hm : c.Few m) (E : Env G R) (ν : (z : Z) → PMF (V z))
    (f : O → Fork X Key S F Sh C A P n) {B : World (Others R S F C A Sd) V O} {q' : ℕ} {o : (G ⊕ Closing S F C A) ⊕ Z → Bool}
    (ho : ∀ x, o (.inl (.inr x)) = true) (h : Law.Calls o B q') :
    (rom (beside E (.random fun _ => unif _)) ν).Pr ((fun r => ∃ i, size ((f r.1).closing i) ≤ links ∧
      Cancels c H ((f r.1).closing i) (r.2 i).1) <$> challenged f B) ≤ (q' + n) * m ^ 2 * εs := by
  refine (rare E _ ν (by positivity) (cancels_le (H := H) h0 hs hm) ?_ ho (challenged_calls (j := 1) f h fun _ => Bool.toNat_le _)).trans_eq
    (by push_cast; ring)
  refine (Needs.false B).bind fun o _ => ?_
  rw [map_eq_pure_bind]
  refine Needs.bind (Needs.each n (fun i (v : (Fin 4 → F) × Sd) => size ((f o).closing i) ≤ links ∧
    Cancels c H ((f o).closing i) v.1) _ fun i => ?_) fun _ h => h
  exact fun r nb => nb
theorem keys_eq (w : Proved c S) : keys (w.map (·.1.2)) = w.keys := by simp [keys, Proved.keys, List.flatMap_map]
theorem not_cancels {o : Fork X Key S F Sh C A P n} {shown} {γ : Fin n → (Fin 4 → F) × Sd} (sm : o.Small links)
    (p : H.Passes shown o.g γ o.top) (nb : ¬ ∃ i, size (o.closing i) ≤ links ∧ Cancels c H (o.closing i) (γ i).1) (i : Fin n) :
    ¬ Cancels c H (o.closing i) (γ i).1 := fun h => nb ⟨i, (size_closing (p.closed i).2.2.count).trans_le (sm _), h⟩
theorem theorem3_proof : Theorem3 := by
  intro X Key S F Sh C Sd A P K Z G _ _ _ _ _ V R c H Γ E ν εs n links m q' B
  refine ⟨fun st h0 e0 hs hm hq => ?_, challenged_costs Γ id B _ _⟩
  refine (wins_le _ h0 _ _ fun r w e ⟨sm, p, na⟩ nb => ?_).trans (add_le_add (add_le_add le_rfl (challenged_rare (H := H) e0 hs hm E ν id (fun _ => rfl) hq)) le_rfl)
  by_contra no
  rw [← e] at p
  exact na (grows_proof _ _ _ _ _ _ _ _ _ c H n r.1 w r.2 st p (not_cancels sm p.1 nb) fun b m h => no ⟨b, keys_eq w ▸ m, h⟩)
theorem current_proof : Current := by
  rintro X Key S F Sh C Sd A P _ _ c H n ⟨g, top, π, x, j, j', e, e', a, a', part⟩ shown γ p
  cases a with
  | absent y => exact p
  | present y d chain past =>
    intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 p.2.2.2.2.2.1.2.2.1)
    refine ⟨r, hr, ?_⟩
    unfold Fork.Agrees at h
    simp only at h
    split at h
    · obtain ⟨t, e⟩ := h; rw [← e]; exact List.mem_getLast?_append_of_mem_getLast? hr
    · exact h ▸ hr

/-! ## With paths -/
omit [Fintype F] [Fintype Sd] [Nonempty Sd]
theorem find_leaves (g : Gen S F Sh C A) (e : ℕ) (y : F) :
    Merkle.find (g.leaves H e) y = (g.at e y).map fun a => H.digest (g.pk, y, a) := by
  simp only [Merkle.find, Gen.leaves, Gen.at, List.find?_map, List.find?_filter, Option.map_map]
  have : (fun a : F × Entry F C => decide (a.2.epoch ≤ e) && ((fun x : F × F => decide (x.1 = y)) ∘ fun a => (a.1, H.digest (g.pk, a))) a) =
      fun a => decide (a.1 = y ∧ a.2.epoch ≤ e) := by funext a; simp [Bool.and_comm]
  simp only [Bool.decide_and, decide_eq_true_eq, Bool.decide_eq_true] at this ⊢
  rw [this]
  refine Option.map_congr fun a ha => ?_
  have := List.find?_some ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp [← this.1]
theorem leaves_nodup {g : Gen S F Sh C A} (h : (g.entries.map (·.1)).Nodup) (e : ℕ) : ((g.leaves H e).map (·.1)).Nodup := by
  rw [Gen.leaves, List.map_map]; exact h.sublist (List.filter_sublist.map _)
theorem Reads.mono {st shown} {p : Pk S F} {look look' : F → Option F → Prop} {x : X} {a : Answer Key S F C}
    (h : Reads c H st shown p look x a) (i : ∀ y v, look y v → look' y v) : Reads c H st shown p look' x a ∧ ∃ y, look y none := by
  cases a with
  | absent y => exact ⟨⟨h.1, h.2.1, i _ _ h.2.2⟩, _, h.2.2⟩
  | present y d chain past =>
    obtain ⟨u, a0, o, l, a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨⟨u, a0, o, l, a1, a2, a3, a4, fun b m => i _ _ (a5 b m), i _ _ a6⟩, _, a6⟩
theorem rooted_accepts {T : Merkle.Tree (Pk S F) F F N} (ap : T.Apart) {g : Gen S F Sh C A} (nd : (g.entries.map (·.1)).Nodup) {e : ℕ}
    (le : g.start ≤ e) {st shown p πs} {x : X} {a : Answer Key S F C} (h : Reads c H st shown p (T.Shows (T.root g.pk (g.leaves H e)) p πs) x a)
    (nb : ∀ b ∈ T.against g.pk (g.leaves H e) p πs, ¬ T.Holds b) : p = g.pk ∧ Accepts c H st shown g e x a := by
  have b := fun y v s => Merkle.binds_proof _ _ _ _ T g.pk p _ πs y v ap (leaves_nodup nd e) s nb
  obtain ⟨r, y, s⟩ := h.mono fun y v s => ((b y v s).2.trans (find_leaves g e y)).symm
  obtain rfl := (b y _ s).1
  exact ⟨rfl, le, r⟩
theorem Rooted.reduce {T : Merkle.Tree (Pk S F) F F N} (ap : T.Apart) {o : Rooted X Key S F Sh C A P N n} {shown γ ks}
    (p : o.Passes c H T shown γ) (nb : ∀ b ∈ o.suspects c H T ks, ¬ Sum.elim (·.Holds c H) T.Holds b) :
    o.toFork.Passes c H shown γ ∧ (∀ b ∈ o.toFork.suspects c H ks, ¬ b.Holds c H) ∧ (o.toFork.Agrees c H → o.Agrees c H) := by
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
theorem rooted_grows_proof : Rooted.Grows := by
  intro X Key S F Sh C Sd A P N _ _ c H T n o w γ st ap p good nb
  obtain ⟨p, nb, h⟩ := Rooted.reduce ap p nb
  exact h (grows_proof _ _ _ _ _ _ _ _ _ c H n o.toFork w γ st p good nb)
theorem rooted_theorem3_proof : Rooted.Theorem3 := by
  intro X Key S F Sh C Sd A P K Z G N _ _ _ _ _ V R c H T Γ E ν εs n links m q' B
  refine ⟨fun st ap h0 e0 hs hm hq => ?_, challenged_costs Γ Rooted.toFork B _ _⟩
  refine (wins_le _ h0 _ _ fun r w e ⟨sm, p, na⟩ nb => ?_).trans
    (add_le_add (add_le_add le_rfl (challenged_rare (H := H) e0 hs hm E ν Rooted.toFork (fun _ => rfl) hq)) le_rfl)
  by_contra no
  rw [← e] at p
  exact na (rooted_grows_proof _ _ _ _ _ _ _ _ _ _ c H T n r.1 w r.2 st ap p (not_cancels sm p.1 nb) fun b m h => no ⟨b, keys_eq w ▸ m, h⟩)
end Vrf.Transparency.Anchored
