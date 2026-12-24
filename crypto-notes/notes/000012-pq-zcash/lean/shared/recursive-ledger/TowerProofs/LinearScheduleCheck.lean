import TowerProofs.KeccakStages
/-! A checker for Sched that runs in linear time. -/
open Finset
namespace TowerProofs.ReferenceVerifier.Vk
variable (k : Vk)
def mark (l : List ℕ) : Array Bool := l.foldl (·.set! · true) (k.P.w.map fun _ => false)
theorem mark_iff : ∀ (l : List ℕ) (a : Array Bool) (i : ℕ), (l.foldl (·.set! · true) a)[i]! = true ↔ a[i]! = true ∨ i ∈ l ∧ i < a.size
  | [], _, _ => by simp
  | x :: l, a, i => by
    rw [List.foldl_cons, mark_iff l]
    by_cases h : i < a.size <;> by_cases e : x = i <;> simp [h, e, Ne.symm, Array.getElem_setIfInBounds]
theorem mk_iff (l i) : (k.mark l)[i]! = true ↔ i ∈ l ∧ i < k.P.w.size := by rw [mark, mark_iff]; by_cases h : i < k.P.w.size <;> simp [h]
def plA (l : ℕ) : Array Bool := k.mark ((List.range' (l + 1) (k.DM - l)).flatMap fun j => (k.cov j 0).toList)
theorem pl_iff (l i) : (k.plA l)[i]! = true ↔ k.Pl l i ∧ i < k.P.w.size := by
  simp only [plA, mk_iff, List.mem_flatMap, List.mem_range'_1, Pl, mem_Ioc]
  exact and_congr_left' (exists_congr fun j => and_congr_left' (by omega))
def nm (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)
def bk (n : ℕ) : Array (List (ℕ × ℕ)) := ((List.range' 1 n).flatMap fun l => (R (k.cov l 1).size).flatMap fun e => (k.terms l e).map fun q => ((k.cov l 1)[e]!, q)).foldl
  (fun a t => a.modify t.2.2 (nm (t.1, t.2.1) :: ·)) (k.P.w.map fun _ => [])
theorem nm_mul (v : ℕ → Q) (p) : v (nm p).1 * v (nm p).2 = v p.1 * v p.2 := by unfold nm; rcases le_total p.1 p.2 with h | h <;> simp [h, mul_comm]
theorem bk_sum (v : ℕ → Q) (n) {i} (h : i < k.P.w.size) : ((k.bk n)[i]!.map fun p => v p.1 * v p.2).sum = k.rem v n i := by
  rw [bk, ((fold_mod (fun p : ℕ × ℕ => v p.1 * v p.2) (fun t : ℕ × ℕ × ℕ => t.2.2) (fun t => nm (t.1, t.2.1)) _ _).2 i (by simpa using h)).1, rem, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simp only [nm_mul, List.map_flatMap, WeightExact.sum_fm, List.map_map, List.range'_eq_map_range, List.flatMap_map, WeightExact.sR]
  simp [h]; rfl
def srt (l : List (ℕ × ℕ)) := l.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2
def pullB (io : Array Bool) (b : Array (List (ℕ × ℕ))) : Array Bool → List ℕ → Bool
  | _, [] => true
  | d, i :: r => io[i]! && !d[i]! && (let d := d.set! i true; (match k.P.w[i]? with
      | some (.sum _ ls ps) => ls.all (fun t => io[t.2]! && !d[t.2]!) && decide (srt (ps.map nm) = srt b[i]!) | _ => false) && pullB io b d r)
theorem pullB_ok {l} : ∀ r dn (d : Array Bool), d.size = k.P.w.size → (∀ i < k.P.w.size, k.Pl l i ∨ i ∈ dn → d[i]! = true) → k.pullB (k.mark k.ord) (k.bk l) d r = true → k.PullOk l dn r
  | [], _, _, _, _, _ => trivial
  | i :: r, dn, d, s, h, b => by
    simp only [pullB, Bool.and_eq_true, mk_iff, Bool.not_eq_true'] at b
    obtain ⟨⟨a, n⟩, x, y⟩ := b
    have h' : ∀ j < k.P.w.size, k.Pl l j ∨ j ∈ i :: dn → (d.set! i true)[j]! = true := fun j m o => (mark_iff [i] d j).mpr (by
      rw [List.mem_cons, or_left_comm] at o; exact o.elim (fun e => .inr ⟨by simp [e], s ▸ m⟩) fun o => .inl (h j m o))
    refine ⟨⟨a.1, not_or.mp fun o => by simp [h i a.2 o] at n⟩, ?_, pullB_ok r _ _ (by simp [s]) h' y⟩
    split at x
    · rename_i c ls ps e
      simp only [Bool.and_eq_true, List.all_eq_true, mk_iff, Bool.not_eq_true', decide_eq_true_eq] at x
      exact ⟨c, ls, ps, e, fun t m => ⟨(x.1 t m).1.1, not_or.mp fun o => by have := (x.1 t m).2; rw [h' _ (x.1 t m).1.2 o] at this; cases this⟩,
        fun v => by rw [← bk_sum k v l a.2, ← ((((List.mergeSort_perm _ _).symm.trans (.of_eq x.2)).trans (List.mergeSort_perm _ _)).map _).sum_eq, List.map_map]; simp only [Function.comp_def, nm_mul]⟩
    · cases x
instance (a b c d) : Decidable (k.Lanes a b c d) := by unfold Lanes; infer_instance
@[noinline] def asc (l : List ℕ) : Bool := decide (l.IsChain (· < ·))
def schedB : Bool := let io := k.mark k.ord; let p0 := k.plA 0; let m0 := k.mark (k.cov 0 0).toList
  (k.P.w.toList.zipIdx.all fun x => match x.1 with | .sum _ ls ps => ls.all (·.2 < x.2) && ps.all fun p => p.1 < x.2 && p.2 < x.2 | _ => true) &&
  ((R (k.DM + 1)).all fun l => k.pullB io (k.bk l) (k.plA l) (k.cov l 0).toList) &&
  ((R k.DM).all fun l => let p := k.plA l; let u := k.cov (l + 1) 1
    decide (0 < u.size ∧ u.size ≤ 2 ^ 40) && (R u.size).all fun e => io[u[e]!]! && !p[u[e]!]! && (k.terms (l + 1) e).all fun q => io[q.1]! && !p[q.1]! && (io[q.2]! && p[q.2]!)) &&
  (asc k.ord && k.ord.all fun i => match k.P.w[i]?, k.key[i]! with
    | some (.sum ..), [] => p0[i]! || m0[i]! | some (.pub t), [] => t < 4 * k.ni | some (.view m a b), m' :: ln => decide ((ln.length = 4 ∧ (m' = m ∨ k.P.mp[m']! = k.P.mp[m]!)) ∧ k.Lanes ln (2 ≤ ·) a b) | _, _ => false) &&
  (k.P.az.all (io[·]!) && decide (k.P.az.length + k.P.fx.length ≤ 2 ^ k.NRB ∧ k.fx.size = k.P.fx.length ∧ k.f.nU ≤ 2 ^ k.LC)) &&
  (k.P.fx.zipIdx.all fun x => k.Lanes k.fx[x.2]! (fun j => j = 2 ∨ j = 3 ∨ j = 5) x.1.1 x.1.2.1) &&
  decide (∀ z < 64, (k.P.mp[0]!)[z]! = Q.of (2 ^ z) ∧ Q.of (2 ^ 64) * Q.of (2 ^ z) = Q.of (2 ^ (64 + z)))
theorem sched_of (h : k.schedB = true) : k.Sched := by
  simp only [schedB, asc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, R, List.mem_range, mk_iff, pl_iff, Bool.not_eq_true', ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  refine ⟨fun i x ls ps y => by have := a (.sum x ls ps, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using y)); dsimp only at this; simpa using this, fun l m => k.pullB_ok _ _ _ ?_ (fun i o p => (pl_iff ..).mpr ⟨by simpa using p, o⟩) (b l (by omega)),
    fun l m => ⟨(c l m).1, fun x o => have t := (c l m).2 x o; ⟨⟨t.1.1.1, fun p => t.1.2 ⟨p, t.1.1.2⟩⟩, fun q u => have t := t.2 q u; ⟨⟨t.1.1.1, fun p => t.1.2 ⟨p, t.1.1.2⟩⟩, t.2.1.1, t.2.2.1⟩⟩⟩,
    ⟨(List.isChain_iff_pairwise.mp d.1).imp ne_of_lt, fun i m => ?_⟩, ⟨fun i m => (e.1 i m).1, e.2⟩, fun i r y => f (r, i) (List.mem_zipIdx_iff_getElem?.mpr y), g⟩
  · unfold plA mark; generalize List.flatMap _ _ = l
    induction l using List.reverseRecOn <;> simp_all
  · have := d.2 i m
    split at this
    · rename_i x y; exact ⟨_, x, by simpa only [Bool.or_eq_true, mk_iff, pl_iff, (Array.getElem?_eq_some_iff.mp x).1, and_true] using this, y⟩
    · rename_i x y; exact ⟨_, x, y, by simpa using this⟩
    · rename_i x y; have := of_decide_eq_true this; exact ⟨_, x, _, _, y, ⟨this.1.1, this.1.2.elim (· ▸ rfl) id⟩, this.2⟩
    · cases this
#print axioms sched_of
end TowerProofs.ReferenceVerifier.Vk
