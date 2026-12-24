import Proofs.LiveInterface
/-! Names, paths and the product test run on honest data. -/
namespace PrimeDesign
variable {α : Type} {E : Env} {C : Ev → Prop} {c : Cfg}
theorem tree_cost {t : Tag} {leaf : List α → Pg W} {s k : Nat} (hl : ∀ m, Cost E (leaf m) k) : ∀ {d : Nat} {l : List α}, Cost E (tree t leaf s d l) (2 ^ d * (k + 1) - 1)
  | 0, l => (hl l).le
  | d + 1, l => by
    have : 0 < 2 ^ d * (k + 1) := Nat.mul_pos (Nat.two_pow_pos d) (Nat.succ_pos k)
    exact ((tree_cost hl).bind fun _ _ => (tree_cost hl).bind fun _ _ => .h).le (by rw [Nat.pow_succ, Nat.mul_right_comm]; omega)
theorem tree_tot {t : Tag} {leaf : List α → Pg W} {s k : Nat} : ∀ {d : Nat} {l : List α}, l.length = s * 2 ^ d →
    (∀ m, m.length = s → m ⊆ l → Tot E C (leaf m) (fun _ => True) k) → Tot E C (tree t leaf s d l) (fun _ => True) (2 ^ d * (k + 1) - 1)
  | 0, l, h1, h2 => (h2 l (by simpa using h1) fun _ h => h).le
  | d + 1, l, h1, h2 => by
    have : 0 < 2 ^ d * (k + 1) := Nat.mul_pos (Nat.two_pow_pos d) (Nat.succ_pos k)
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h1
    exact ((tree_tot (by rw [List.length_take]; omega) fun m a b => h2 m a fun _ h => List.take_subset _ _ (b h)).bind fun _ _ _ =>
      (tree_tot (by rw [List.length_drop]; omega) fun m a b => h2 m a fun _ h => List.drop_subset _ _ (b h)).bind fun _ _ _ =>
      Tot.h.mono (fun _ _ _ => trivial) (Nat.le_refl _)).le (by rw [Nat.pow_succ, Nat.mul_right_comm]; omega)
theorem path_cost {t : Tag} {x : W} {i : Nat} : ∀ {l : List W}, Cost E (path t x i l) l.length
  | [] => .pure
  | _ :: _ => path_cost.bind fun _ _ => .h
theorem sibs_cost {t : Tag} {leaf : List α → Pg W} {s k i : Nat} (hl : ∀ m, Cost E (leaf m) k) : ∀ {d : Nat} {l : List α}, Cost E (sibs t leaf s i d l) (2 ^ d * (k + 1))
  | 0, l => Cost.pure.le
  | d + 1, l => by
    unfold sibs
    split <;> exact ((tree_cost hl).bind fun _ _ => (sibs_cost hl).bind fun _ _ => .pure).le (by rw [Nat.pow_succ, Nat.mul_right_comm]; omega)
/-- The siblings of leaf i lead from it to the root. -/
theorem sibs_ok {t : Tag} {leaf : List α → Pg W} {s i : Nat} : ∀ {d : Nat} {l : List α} {r : W}, l.length ≤ s * 2 ^ d → Ok E C (tree t leaf s d l) r →
    ∃ sb x, Ok E C (sibs t leaf s i d l) sb ∧ sb.length = d ∧ Ok E C (leaf ((l.drop (s * (i % 2 ^ d))).take s)) x ∧ Ok E C (path t x i sb) r
  | 0, l, r, h0, h1 => ⟨[], r, ok_pure.mpr rfl, rfl, by
      simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, List.drop_zero, Nat.mul_one] at h0 ⊢; rw [List.take_of_length_le h0]; exact h1, ok_pure.mpr rfl⟩
  | d + 1, l, r, h0, h1 => by
    simp only [tree, ok_bind, ok_h] at h1
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    have hm : i % 2 ^ (d + 1) = i % 2 ^ d + 2 ^ d * (i.testBit d).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ d) with e | e <;> simp [e]
    have hlt : i % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h0
    cases hb' : i.testBit d
    · obtain ⟨sb, x, h2, h3, h4, h5⟩ := sibs_ok (i := i) (List.length_take_le _ _) ha
      refine ⟨b :: sb, x, by simpa [sibs, hb'] using ⟨hb, h2⟩, by simp [h3], ?_, by simpa [path, h3, hb'] using ⟨_, h5, h1⟩⟩
      have : s * (i % 2 ^ d) + s ≤ s * 2 ^ d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at h4
      simpa only [hm, hb', Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using h4
    · obtain ⟨sb, x, h2, h3, h4, h5⟩ := sibs_ok (i := i) (by rw [List.length_drop]; omega) hb
      refine ⟨a :: sb, x, by simpa [sibs, hb'] using ⟨ha, h2⟩, by simp [h3], ?_, by simpa [path, h3, hb'] using ⟨_, h5, h1⟩⟩
      rw [List.drop_drop] at h4
      simpa only [hm, hb', Bool.toNat_true, Nat.mul_one, Nat.mul_add, Nat.add_comm] using h4
theorem le_lg (n : Nat) : n ≤ 2 ^ lg n := by
  have := Nat.lt_log2_self (n := 2 * n - 1); rw [Nat.pow_succ] at this; unfold lg; omega
theorem lg_le {n d : Nat} (h1 : n ≤ 2 ^ d) : lg n ≤ d := by
  unfold lg
  by_cases h0 : 2 * n - 1 = 0
  · simp [h0]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by rw [Nat.pow_succ]; omega))
theorem lg_pow (d : Nat) : lg (2 ^ d) = d := Nat.le_antisymm (lg_le (Nat.le_refl _)) ((Nat.pow_le_pow_iff_right (by decide)).mp (le_lg _))
theorem pow_lg (n : Nat) : 2 ^ lg n ≤ 2 * n + 1 := by
  unfold lg
  by_cases h0 : 2 * n - 1 = 0
  · simp [h0]
  · have := Nat.log2_self_le h0; omega
/-- The depth of a filled list. -/
theorem fill_len (hc : c.Ok) (l : List W) : ∃ d, (fill c l).length = c.ch * 2 ^ d ∧ lg ((fill c l).length / c.ch) = d ∧ 2 ^ d ≤ 2 * l.length + 1 ∧
    (l.length ≤ c.room → d ≤ c.dl) := by
  have h0 := hc.2.1
  have h1 := le_lg ((l.length + c.ch - 1) / c.ch)
  have h2 := Nat.div_add_mod (l.length + c.ch - 1) c.ch
  have h3 := Nat.mod_lt (l.length + c.ch - 1) h0
  have h4 := Nat.mul_le_mul_left c.ch h1
  have e : (fill c l).length = c.ch * 2 ^ lg ((l.length + c.ch - 1) / c.ch) := by simp only [fill, List.length_append, List.length_replicate]; omega
  refine ⟨_, e, by rw [e, Nat.mul_div_cancel_left _ h0, lg_pow], Nat.le_trans (pow_lg _) ?_, fun h => lg_le ?_⟩
  · have : (l.length + c.ch - 1) / c.ch < l.length + 1 := (Nat.div_lt_iff_lt_mul h0).mpr (by
      have := Nat.mul_le_mul_left l.length (h0 : 1 ≤ c.ch); rw [Nat.succ_mul]; omega)
    omega
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).mpr (by unfold Cfg.room at h; rw [Nat.succ_mul, Nat.mul_comm]; omega))
theorem chunks_cost {d : Nat} {l : List W} : Cost E (chunks c d l) (2 ^ d * 2 - 1) := (Cost.need.bind fun _ _ => tree_cost (k := 1) fun _ => .h).le
theorem chunks_tot {d : Nat} {l : List W} (h1 : l.length = c.ch * 2 ^ d) : Tot E C (chunks c d l) (fun _ => True) (2 ^ d * 2 - 1) :=
  Tot.need_ h1 (tree_tot (k := 1) h1 fun _ _ _ => Tot.h.mono (fun _ _ _ => trivial) (Nat.le_refl _))
theorem nm_cost (hc : c.Ok) {k : Kind} {l : List W} : Cost E (nm c k l) (4 * l.length + 2) := by
  obtain ⟨d, _, h2, h3, _⟩ := fill_len hc l
  have := Nat.two_pow_pos d
  simp only [nm, Op.name, h2]
  exact (Cost.need.bind fun _ _ => chunks_cost.bind fun _ _ => .h).le
theorem nm_tot (hc : c.Ok) {k : Kind} {l : List W} (hl : l.length ≤ c.room) : Tot E C (nm c k l) (fun _ => True) (4 * l.length + 2) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := fill_len hc l
  have := Nat.two_pow_pos d
  simp only [nm, Op.name, h2]
  exact Tot.need_ (h4 hl) (((chunks_tot h1).bind fun _ _ _ => Tot.h.mono (fun _ _ _ => trivial) (Nat.le_refl _)).le)
theorem name_cost (hc : c.Ok) {k : Kind} {l : List W} : Cost E (name c k l) (4 * l.length + 2) := (Cost.need.bind fun _ _ => nm_cost hc).le
theorem name_tot (hc : c.Ok) {k : Kind} {l : List W} (hl : l.length ≤ c.room) (h1 : l.Pairwise (· < ·)) (h0 : 0 ∉ l) :
    Tot E C (name c k l) (Ok E C (nm c k l)) (4 * l.length + 2) := Tot.need_ ⟨h1, h0⟩ ((nm_tot hc hl).mono (fun _ h _ => h) (Nat.le_refl _))
theorem room_pos (hc : c.Ok) : 1 ≤ c.room := Nat.mul_pos hc.2.1 (Nat.two_pow_pos _)
theorem name_one (hc : c.Ok) {k : Kind} {x : W} (h0 : x ≠ 0) : Tot E C (name c k [x]) (Ok E C (nm c k [x])) 6 :=
  name_tot hc (room_pos hc) (by simp) (by simpa using h0.symm)
theorem name_nil (hc : c.Ok) {k : Kind} : Tot E C (name c k []) (Ok E C (nm c k [])) 2 := name_tot hc (Nat.zero_le _) .nil (by simp)
theorem sorted_lt {l : List W} (h1 : l.Nodup) : (sorted l).Pairwise (· < ·) := by
  have h2 : (sorted l).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c h g => by simp only [decide_eq_true_eq] at *; exact BitVec.le_trans h g)
      (fun a b => by simpa using BitVec.le_total a b) l
  exact (h2.and ((sorted_perm l).nodup_iff.mpr h1)).imp fun ⟨a, b⟩ => BitVec.lt_of_le_ne (by simpa using a) b
/-- The product test passes on a permutation; each name costs at most k. -/
theorem same_tot (G : Fine E C) {ctx : W} {L R : List Part} {k : Nat} (h1 : ∀ n o, .set n o ∈ L ++ R → Ok E C (o.name c) n ∧ Cost E (o.name c) k)
    (h2 : (L.flatMap (·.mem)).Perm (R.flatMap (·.mem))) (h3 : (L.flatMap (·.mem)).length ≤ 2 * c.room) :
    Tot E C (same c ctx L R) (fun _ => True) ((L ++ R).length * k + 3) := by
  suffices t : Tot E C ((L ++ R).mapM (·.key c)) (All2 (fun _ _ => True) (L ++ R)) ((L ++ R).length * k) by
    unfold same; split
    · exact t.bind fun _ _ _ => (Ok.tot (a := ()) (ok_need.mpr h2) Cost.need).mono (fun _ _ _ => trivial) (Nat.zero_le _)
    · exact t.bind fun ks _ _ => Tot.h_ fun a _ => Tot.h_ fun b _ =>
        Tot.need_ ⟨h3, h2.length_eq ▸ h3, G.comm _ _ _ _ h2⟩ fun _ => ⟨(), ok_say.mpr ⟨G.sm _ _ h2, ok_pure.mpr rfl⟩, Nat.le_refl _, trivial⟩
  refine Tot.mapM fun p hp => ?_
  cases p with
  | word w => exact .pure trivial
  | set n o => exact ((h1 n o hp).1.tot (h1 n o hp).2).then (fun _ _ e => Tot.need_ e (.pure trivial)) (Nat.le_refl _)
theorem lst_mem {k : Kind} {n : W} {l : List W} (h0 : 0 ∉ l) : (lst k n (fill c l)).mem = l := nz_fill h0
end PrimeDesign
