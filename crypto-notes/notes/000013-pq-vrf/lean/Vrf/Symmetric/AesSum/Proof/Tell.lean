import Vrf.Symmetric.AesSum.Proof.Game
import Vrf.Symmetric.AesSum.Proof.Pick
import Vrf.Symmetric.AesSum.Proof.Forest
import Vrf.Symmetric.AesSum.Proof.Shapes
/-! # Values under a permutation against uniform values, on fixed tables -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function
open scoped ENNReal

theorem joined_congr {X : Type} {L L' : List (X × X)} (h : ∀ e, e ∈ L ↔ e ∈ L') : Joined L = Joined L' := by
  unfold Joined; simp only [h]
section Potential
variable {X : Type} [Fintype X] [AddCommGroup X]
/-- A bound on the chance of a clash in a forest with at most B pairs. -/
def risk (B : ℕ) (L : List ((X × X) × X)) : ℝ≥0∞ :=
  if Forest (L.map (·.1)) ∧ pairs (L.map (·.1)) ≤ B then
    if Clash L then 1 else (B - pairs (L.map (·.1)) : ℕ) / Fintype.card X else 0
theorem risk_step (xor : ∀ x : X, x + x = 0) (B : ℕ) (L : List ((X × X) × X)) (e : X × X) :
    mean (unif X) (fun v => risk B ((e, v) :: L)) ≤ risk B L := by
  by_cases h : Forest (e :: L.map (·.1)) ∧ pairs (e :: L.map (·.1)) ≤ B
  swap
  · exact mean_le _ fun v _ => by rw [risk, List.map_cons, if_neg h]; exact zero_le
  have p : size (L.map (·.1)) e.1 * size (L.map (·.1)) e.2 + pairs (L.map (·.1)) ≤ B := h.2
  rw [risk, if_pos ⟨h.1.2, by omega⟩]
  split_ifs with c
  · exact mean_le _ fun v _ => by
      rw [risk, List.map_cons, if_pos h, if_pos (show Clash ((e, v) :: L) from
        c.imp fun u => .imp fun w k => ⟨k.1, fun f s => k.2 f fun r m => s r (.tail _ m)⟩)]
  refine (mean_mono (g' := fun v => ind (v ∈ {v | Clash ((e, v) :: L)}) + (B - pairs (e :: L.map (·.1)) : ℕ) / Fintype.card X) _
    fun v _ => ?_).trans ?_
  · rw [risk, List.map_cons, if_pos h]
    split_ifs with k
    · rw [ind_pos (p := v ∈ _) k]; exact le_self_add
    · exact le_add_self
  rw [mean_add_const]
  refine (add_le_add_left (mean_unif_set _ (size (L.map (·.1)) e.1 * size (L.map (·.1)) e.2) ?_) _).trans ?_
  · rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast clash_few xor h.1 c
  · rw [← ENNReal.add_div, ← Nat.cast_add]
    gcongr
    simp only [pairs]; omega
end Potential

namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type}
/-- The requested inputs with their uniform values, newest first. -/
abbrev Seen (C : Setting) := List (C.In × C.X)
def look (l : C.Seen) (x : C.In) : Option C.X := (l.find? (·.1 = x)).map (·.2)
/-- The ideal answers to requests. -/
def memo : (c : C.values.Ask) → C.Seen → PMF (C.values.Reply c × C.Seen)
  | .output x, l => (look l x).elim ((unif C.X).map fun v => (some v, (x, v) :: l)) fun v => .pure (some v, l)
  | .act a, _ => a.elim
  | .peek p, _ => p.elim
theorem look_some {l : C.Seen} {x v} (h : look l x = some v) : (x, v) ∈ l := by
  obtain ⟨⟨y, w⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : y = x := by simpa using List.find?_some e
  exact List.mem_of_find?_eq_some e
theorem look_none {l : C.Seen} {x} (h : look l x = none) : x ∉ l.map (·.1) := by
  simp only [look, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at h
  exact fun m => (List.mem_map.1 m).elim fun r e => h r e.1 e.2
/-- The real answers. -/
def gives (G : (x : C.Call) → C.Ans x) (pk : C.PK) (f : C.X → C.X) : (c : C.values.Ask) → C.values.Reply c
  | .output x => some (C.val G f pk x)
  | .act a => a.elim
  | .peek p => p.elim
/-- The edges with their sums, the key's edge last. -/
def sums (G : (x : C.Call) → C.Ans x) (pk : C.PK) (l : C.Seen) : List ((C.X × C.X) × C.X) :=
  l.map (fun r => (C.edge G pk r.1, r.2)) ++ [((C.root G pk.1, C.root G pk.1 + C.one), pk.2.1 + pk.2.2)]
def Good (G : (x : C.Call) → C.Ans x) (t n : ℕ) (pk : C.PK) (l : C.Seen) : Prop := Forest ((sums G pk l).map (·.1)) ∧
  (∀ u, size ((sums G pk l).map (·.1)) u ≤ 2 * t) ∧ ¬ Clash (sums G pk l) ∧ l.length ≤ n
/-- The share of permutations that is not missing. -/
def share (C : Setting) (t n : ℕ) : ℝ≥0∞ :=
  .ofReal (1 - t * (n + 1 : ℕ) * (2 * (n + 1 : ℕ) / C.N) ^ 2 / (1 - 2 * t * (2 * (n + 1 : ℕ)) / C.N))

theorem good_le {t n : ℕ} (hN : 2 * t * (2 * (n + 1)) < Fintype.card C.X) (pk : C.PK) (φ : α → ℝ≥0∞)
    (p : Prog C.values.Ask C.values.Reply α) (l : C.Seen) :
    C.share t n * (Fintype.card C.X : ℝ≥0∞)⁻¹ ^ (l.length + 2) *
        mean (lawWith memo p l) (fun u => ind (Good G t n pk u.2) * φ u.1) ≤
      mean (unif (Equiv.Perm C.X)) fun π => ind (Solves (sums G pk l) π ∧ π (C.root G pk.1) = pk.2.1) *
        mean (fixed (gives G pk π) p) φ := by
  induction p generalizing l with
  | ret a =>
    simp only [lawWith, fixed, mean_pure, mean_mul_const, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    by_cases g : Good G t n pk l
    · rw [ind_pos g, mul_one]
      have := forest_likely C.xor g.1 g.2.1 g.2.2.1 (m := n + 1) (by simpa [sums] using g.2.2.2) hN (C.root G pk.1) pk.2.1
      simpa [sums, share] using this
    · rw [ind_neg g, mul_zero]; exact zero_le
  | draw d k ih =>
    simp only [lawWith, fixed, mean_bind, ← mean_mul]
    rw [mean_comm]
    exact mean_mono _ fun b _ => by simpa only [mean_mul] using ih b l
  | ask c k ih =>
    rcases c with x | a | p
    swap; · exact a.elim
    swap; · exact p.elim
    rw [lawWith, mean_bind, memo]
    cases h : look l x with
    | some v =>
      refine le_trans (le_of_eq (congrArg _ (mean_pure _ _))) ((ih (some v) l).trans (mean_mono _ fun π _ => ?_))
      by_cases s : Solves (sums G pk l) π ∧ π (C.root G pk.1) = pk.2.1
      · have : C.val G π pk x = v := s.1 (_, v) (List.mem_append_left _ (List.mem_map_of_mem (look_some h)))
        rw [← this]; rfl
      · rw [ind_neg s, zero_mul, zero_mul]
    | none =>
      refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum (s := Finset.univ) fun v _ => ih (some v) ((x, v) :: l)).trans ?_)
      · rw [Option.elim_none, mean_map, mean_unif, ENNReal.div_eq_inv_mul, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [mul_assoc (C.share t n), ← pow_succ]; rfl
      · rw [← mean_sum]
        refine mean_mono _ fun π _ => ?_
        rw [Finset.sum_eq_single (C.val G π pk x) (fun v _ ne => by
          rw [ind_neg fun s => ne (s.1 (_, v) List.mem_cons_self).symm, zero_mul]) (by simp)]
        exact mul_le_mul_left (ind_mono fun s => ⟨fun r m => s.1 r (.tail _ m), s.2⟩) _
/-- From the seed s: the good part of the ideal game lies below the game on a permutation. -/
theorem good_key {t n : ℕ} (hN : 2 * t * (2 * (n + 1)) < Fintype.card C.X) (s : C.Seed) (φ : α → ℝ≥0∞)
    (p : C.PK → Prog C.values.Ask C.values.Reply α) :
    C.share t n * mean (unif (C.X × C.X)) (fun y => mean (lawWith memo (p (s, y)) []) fun u => ind (Good G t n (s, y) u.2) * φ u.1) ≤
      mean (unif (Equiv.Perm C.X)) fun π => mean (fixed (gives G (s, C.keyOf G s π) π) (p (s, C.keyOf G s π))) φ := by
  rw [mean_split _ (fun π : Equiv.Perm C.X => C.keyOf G s π) fun π y => mean (fixed (gives G (s, y) π) (p (s, y))) φ,
    mean_unif, ENNReal.div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) ((good_le (G := G) hN (s, y) φ (p (s, y)) []).trans
    (mean_mono _ fun π _ => mul_le_mul_left (ind_mono fun e => Prod.ext e.2 ?_) _))
  · rw [← mul_assoc]; simp [← ENNReal.inv_pow, ← sq]
  · have := e.1 _ (List.mem_append_right _ List.mem_cons_self)
    exact add_left_cancel (a := y.1) (e.2 ▸ this)

theorem memo_inv {n : ℕ} {p : Prog C.values.Ask C.values.Reply α} (hp : Law.Calls (fun c => C.requests (.inr c)) p n) :
    ∀ u ∈ (lawWith memo p []).support, (u.2.map (·.1)).Nodup ∧ u.2.length ≤ n := fun u hu => by
  have step (c l) (r) (hr : r ∈ (memo (C := C) c l).support) : r.2 = l ∨ ∃ x v, c = .output x ∧ look l x = none ∧ r.2 = (x, v) :: l := by
    rcases c with x | a | p
    swap; · exact a.elim
    swap; · exact p.elim
    rw [memo] at hr
    cases h : look l x with
    | some v => rw [h] at hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hr))
    | none => rw [h] at hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨x, v, rfl, h, rfl⟩
  refine ⟨lawWith_inv (Inv := fun l : C.Seen => (l.map (·.1)).Nodup) (fun c l h r hr => ?_) p (s := []) List.nodup_nil u hu, ?_⟩
  · rcases step c l r hr with e | ⟨x, v, -, k, e⟩ <;> rw [e]
    exacts [h, List.nodup_cons.2 ⟨look_none k, h⟩]
  · have := lawWith_grows (μ := fun l : C.Seen => (l.length : ℕ∞)) (k := 1) (fun c l r hr => by
      rcases step c l r hr with e | ⟨x, v, rfl, -, e⟩ <;> rw [e] <;> simp [requests]) hp [] u hu
    simpa using this
theorem clash_le (B : ℕ) (s : C.Seed) (p : C.PK → Prog C.values.Ask C.values.Reply α) :
    mean (unif (C.X × C.X)) (fun y => mean (lawWith memo (p (s, y)) []) fun u => risk B (sums G (s, y) u.2)) ≤
      B / Fintype.card C.X := by
  refine (mean_mono _ fun y _ => mean_lawWith_le_potential (Ψ := fun l => risk B (sums G (s, y) l)) (fun c l => ?_) _ []).trans ?_
  · rcases c with x | a | p
    swap; · exact a.elim
    swap; · exact p.elim
    rw [memo]
    cases look l x with
    | some v => exact (mean_pure _ _).le
    | none => exact (mean_map _ _ _).le.trans (risk_step C.xor B (sums G (s, y) l) (C.edge G (s, y) x))
  · rw [mean_unif_prod]
    refine mean_le _ fun a _ => ((mean_unif_equiv (Equiv.addLeft a) fun v =>
      risk B [((C.root G s, C.root G s + C.one), v)]).le.trans (risk_step C.xor B [] _)).trans ?_
    simp [risk, Forest, pairs, not_clash_nil]
/-- The listed points with their edges. -/
def points (G : (x : C.Call) → C.Ans x) (pk : C.PK) (l : C.Seen) : List ((C.PK × C.In) × C.X × C.X) :=
  l.map fun r => ((pk, r.1), C.edge G pk r.1)
theorem shape_cases (t : ℕ) {n : ℕ} (pk : C.PK) {l : C.Seen} (nd : (l.map (·.1)).Nodup) (len : l.length ≤ n) :
    (∃ k ∈ Finset.range n, Picks (Cycle (t := k) (C.root G pk.1) (C.root G pk.1 + C.one)) (points G pk l)) ∨
      Picks (Tree (t := t)) (points G pk l) ∨
      Forest ((sums G pk l).map (·.1)) ∧ ∀ u, size ((sums G pk l).map (·.1)) u ≤ 2 * t := by
  have pick {k} (S : (Fin k → C.X × C.X) → Prop) (j : Fin k → C.In) (inj : Injective j) (m : ∀ i, j i ∈ l.map (·.1))
      (s : S (C.edge G pk ∘ j)) : Picks S (points G pk l) :=
    ⟨fun i => ((pk, j i), _), fun i => by
      obtain ⟨r, hr, e⟩ := List.mem_map.1 (m i); exact List.mem_map.2 ⟨r, hr, by rw [e]; rfl⟩,
      fun a b e => inj (congrArg Prod.snd e), s⟩
  have join (l : C.Seen) : Joined ((sums G pk l).map (·.1)) = Joined (C.edges G pk (l.map (·.1))) :=
    joined_congr fun e => by simp [sums, edges, or_comm]
  by_cases F : Forest ((sums G pk l).map (·.1))
  swap
  · have (l' : C.Seen) (sf : l' <:+ l) (F : ¬ Forest ((sums G pk l').map (·.1))) : ∃ k ∈ Finset.range n,
        Picks (Cycle (t := k) (C.root G pk.1) (C.root G pk.1 + C.one)) (points G pk l) := by
      induction l' with
      | nil => exact (F ⟨fun j => C.step (by simpa using j (· = C.root G pk.1) (by simp)), trivial⟩).elim
      | cons r l' ih =>
        by_cases j : Joined ((sums G pk l').map (·.1)) (C.edge G pk r.1).1 (C.edge G pk r.1).2
        swap; · exact ih ((List.suffix_cons _ _).trans sf) fun F' => F ⟨j, F'⟩
        obtain ⟨k, hk, e, inj, m, cyc⟩ := exists_cycle (C.edge G pk) (l'.map (·.1))
          (List.nodup_cons.1 (nd.sublist (sf.map (·.1)).sublist)).1 (join l' ▸ j)
        have := sf.length_le
        exact ⟨k, Finset.mem_range.2 (by simp at this hk; omega), pick _ e inj (fun i => (sf.map (·.1)).subset (m i)) cyc⟩
    exact .inl (this l (List.suffix_refl _) F)
  by_cases T : ∀ u, size ((l.map (·.1)).map (C.edge G pk)) u ≤ t
  swap
  · obtain ⟨u, hu⟩ := not_forall.1 T
    obtain ⟨e, inj, m, tr⟩ := exists_tree (C.edge G pk) _ (not_le.1 hu)
    exact .inr (.inl (pick _ e inj m tr))
  exact .inr (.inr ⟨F, fun u => by rw [size, join]; exact size_cons_le T _ u⟩)
theorem not_good {t n : ℕ} {pk : C.PK} {l : C.Seen} (nd : (l.map (·.1)).Nodup) (len : l.length ≤ n) (h : ¬ Good G t n pk l) :
    1 ≤ ∑ k ∈ Finset.range n, ind (Picks (Cycle (t := k) (C.root G pk.1) (C.root G pk.1 + C.one)) (points G pk l)) +
      ind (Picks (Tree (t := t)) (points G pk l)) + risk (t * (n + 1)) (sums G pk l) := by
  rcases shape_cases (G := G) t pk nd len with c | c | ⟨F, s⟩
  · exact ((ind_pos c).ge.trans (ind_exists_mem_le _ _)).trans (le_self_add.trans le_self_add)
  · exact (ind_pos c).ge.trans (le_add_self.trans le_self_add)
  have p := (pairs_le F s).trans (Nat.mul_le_mul_left t (show _ ≤ n + 1 by simpa [sums] using len))
  rw [risk, if_pos ⟨F, p⟩, if_pos (not_not.1 fun c => h ⟨F, s, c, len⟩)]
  exact le_add_self
end Setting
end Vrf.Symmetric.AesSum
