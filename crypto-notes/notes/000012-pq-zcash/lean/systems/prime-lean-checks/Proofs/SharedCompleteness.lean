import Proofs.LiveNames
import Proofs.ArchiveEpochs
import Proofs.TreeFileLaws
import HostPrograms.HistoryHostCommon
/-! Completeness lemmas shared by the histories: stamps of an epoch, trees, files. -/
set_option linter.deprecated false
namespace PrimeDesign
variable {α : Type} {c : Cfg} {E : Env} {C : Ev → Prop}
namespace BuilderHist
variable {B : List Blk} {x : W}
theorem eps_snoc {b : Blk} {e} : eps c (B ++ [b]) e = eps c B e ++ if c.ep B.length = e then b else [] := by
  simp only [eps, List.zipIdx_append, List.filter_append, List.flatMap_append, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
  congr 1; split <;> simp [*]
theorem mem_eps {e} {y : Stp} : y ∈ eps c B e ↔ ∃ t b, B[t]? = some b ∧ c.ep t = e ∧ y ∈ b := by
  simp only [eps, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Prod.exists, List.mk_mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨b, t, ⟨h1, h2⟩, h3⟩ => ⟨t, b, h1, h2, h3⟩, fun ⟨t, b, h1, h2, h3⟩ => ⟨b, t, ⟨h1, h2⟩, h3⟩⟩
theorem eps_late {e} (h1 : c.ep (B.length - 1) < e) : eps c B e = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
  obtain ⟨t, b, h2, h3, _⟩ := mem_eps.mp hy
  have := (List.getElem?_eq_some_iff.mp h2).1
  have := ep_mono (c := c) (show t ≤ B.length - 1 by omega); omega
theorem epw_eps {e} : epw c B e = (eps c B e).flatMap (·.2) := by simp only [epw, eps, List.flatMap_assoc]
theorem tip_cons {a y b r e} : tip (a, (y, b) :: r) e = if e = y then b else tip (a, r) e := by
  simp only [tip, List.lookup_cons]; split <;> rename_i k <;> simp at k <;> simp [k]
theorem tip_mem {e a} : ∀ {r : List (Nat × W)} {z}, (e, a) ∈ r → (e, tip (z, r) e) ∈ r
  | (y, b) :: r, z, h1 => by
    rw [tip_cons]; split
    · simp [*]
    · exact List.mem_cons_of_mem _ (tip_mem ((List.mem_cons.mp h1).resolve_left fun k => by cases k; contradiction))
theorem run_stp {Hi : Hist} {s} (r : Run c Hi E C B s) : ∀ b ∈ B, ∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ [] := by
  induction r with
  | nil => simp
  | snoc _ _ hn _ ih =>
    intro b hb
    rcases List.mem_append.mp hb with w | w
    · exact ih b w
    · obtain rfl := List.mem_singleton.mp w; exact fun x hx => ⟨(hn x hx).1, (hn x hx).2.1⟩
/-- An epoch has few stamps. -/
theorem eps_len {e N} : ∀ {B : List Blk}, (∀ b ∈ B, b.length * 2 ^ c.lgE ≤ N) →
    (eps c B.reverse e).length * 2 ^ c.lgE ≤ N * min (2 ^ c.lgE) (B.length - e * 2 ^ c.lgE)
  | [], _ => by simp [eps]
  | b :: B, h1 => by
    have ih := eps_len (e := e) fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    have h2 := h1 b List.mem_cons_self
    rw [List.reverse_cons, eps_snoc, List.length_append, List.length_reverse, List.length_cons, Nat.add_mul]
    split
    · rename_i k
      have k1 : e = B.length / 2 ^ c.lgE := k.symm
      have := Nat.div_add_mod' B.length (2 ^ c.lgE); have := Nat.mod_lt B.length (Nat.two_pow_pos c.lgE)
      rw [k1] at ih ⊢
      rw [show min (2 ^ c.lgE) (B.length + 1 - B.length / 2 ^ c.lgE * 2 ^ c.lgE) = min (2 ^ c.lgE) (B.length - B.length / 2 ^ c.lgE * 2 ^ c.lgE) + 1 by omega, Nat.mul_succ]
      omega
    · exact Nat.le_trans (by simpa using ih) (Nat.mul_le_mul_left _ (by omega))
theorem eps_few {e N} (h1 : ∀ b ∈ B, b.length * 2 ^ c.lgE ≤ N) : (eps c B e).length ≤ N := by
  have := eps_len (c := c) (e := e) (B := B.reverse) (by simpa using h1)
  rw [List.reverse_reverse] at this
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans this (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))) (Nat.two_pow_pos _)
theorem epw_len {e} : (epw c B e).length ≤ (B.flatMap (·.flatMap (·.2))).length := by
  have : B.flatMap (·.flatMap (·.2)) = B.zipIdx.flatMap (·.1.flatMap (·.2)) := by
    conv => lhs; rw [← List.zipIdx_map_fst 0 B, List.flatMap_map]
  rw [this, epw]
  generalize B.zipIdx = l
  induction l with
  | nil => simp
  | cons x l ih => rw [List.filter_cons]; split <;> simp only [List.flatMap_cons, List.length_append] <;> omega
theorem unit_ge {e} : 4096 * (epw c B e).length + 65536 * 2 ^ (c.cb + c.cd) ≤ unit c B := by
  have h1 := epw_len (c := c) (B := B) (e := e)
  have h2 := Nat.two_pow_pos (c.cb + c.cd)
  rw [unit, Nat.pow_add (n := 12), Nat.mul_add, Nat.mul_add]
  have := Nat.mul_le_mul (show 4096 ≤ 2 ^ (c.cb + c.cd) * 2 ^ 12 by omega) h1
  omega
/-- The stamps of M are named and not empty. -/
def Nm (c : Cfg) (E : Env) (C : Ev → Prop) (M : List (W × Stp)) : Prop := ∀ m ∈ M, Ok E C (name c .tg m.2.2) m.2.1 ∧ m.2.2 ≠ []
theorem Nm.len : ∀ {M}, Nm c E C M → M.length ≤ (wds M).length
  | [], _ => Nat.zero_le _
  | m :: M, h1 => by
    have := Nm.len (M := M) fun m hm => h1 m (List.mem_cons_of_mem _ hm)
    have := List.length_pos_iff.mpr (h1 m List.mem_cons_self).2
    simp only [wds, List.flatMap_cons, List.length_append, List.length_cons] at *; omega
theorem pth_ok (hc : c.Ok) {d l r j up} (h1 : Ok E C (chunks c d l) r) (h2 : x ∈ l) (h0 : x ≠ 0) : Tot E C (pth c x d l j up)
    (fun p => p.sibs.length = d ∧ p.j = j ∧ p.up = up ∧ Tot E C (p.root c x) (· = r) (d + 1)) (2 ^ d * 2) := by
  simp only [chunks, ok_bind, ok_need] at h1
  obtain ⟨_, hl, h1⟩ := h1
  have c0 := hc.2.1
  have i0 := List.idxOf_lt_length_of_mem h2
  have i1 : l.idxOf x / c.ch < 2 ^ d := (Nat.div_lt_iff_lt_mul c0).mpr (by rw [Nat.mul_comm]; omega)
  have i2 := Nat.div_add_mod (l.idxOf x) c.ch
  have i3 := Nat.mod_lt (l.idxOf x) c0
  have i4 : c.ch * (l.idxOf x / c.ch) + c.ch ≤ c.ch * 2 ^ d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ i1
  obtain ⟨sb, y, k1, k2, k3, k4⟩ := sibs_ok (i := l.idxOf x / c.ch) (Nat.le_of_eq hl) h1
  rw [Nat.mod_eq_of_lt i1, ok_h] at k3
  refine (k1.tot (sibs_cost (k := 1) fun _ => .h)).then fun _ _ e => ?_
  subst e
  refine .pure ⟨k2, rfl, rfl, Tot.need_ ⟨h0, ?_, ?_⟩ (Tot.h_ fun w hw => ?_)⟩
  · refine List.mem_of_getElem? (i := l.idxOf x % c.ch) ?_
    rw [List.getElem?_take_of_lt i3, List.getElem?_drop, i2, List.getElem?_eq_getElem i0, List.getElem_idxOf]
  · rw [List.length_take, List.length_drop]; omega
  · cases hw.fn k3; exact (k4.tot path_cost).le
end BuilderHist
namespace SparseTrees
theorem cost_of {p : Pg α} {Q : α → Prop} {n : Nat} (h1 : Tot E (fun _ => True) p Q n) : Cost E p n := let ⟨_, _, h2, _⟩ := h1 fun _ _ => trivial; h2
theorem split_len (l : List W) (k d : Nat) : 2 * d * (l.take k).length + 2 * d * (l.drop k).length = 2 * d * l.length := by
  rw [← Nat.mul_add, ← List.length_append, List.take_append_drop]
theorem tot_h {t : Tag} {l : List W} : Tot E C (h t l) (fun _ => True) 1 := Tot.h.mono (fun _ _ _ => trivial) (Nat.le_refl _)
theorem sparse_tot {t : Tag} : ∀ (d : Nat) (l : List W), Tot E C (sparse t d l) (fun _ => True) (2 * d * l.length + 1)
  | d, [] => by rw [sparse_nil]; exact tot_h.le
  | 0, _ :: _ => .pure trivial
  | d + 1, x :: l => by
    have := split_len (x :: l) (2 ^ d) d
    simp only [sparse]
    refine ((sparse_tot d _).bind fun _ _ _ => (sparse_tot d _).bind fun _ _ _ => tot_h).le ?_
    rw [Nat.mul_add 2, Nat.add_mul]; simp only [List.length_cons] at *; omega
theorem sparse_cost {t : Tag} (d : Nat) (l : List W) : Cost E (sparse t d l) (2 * d * l.length + 1) := cost_of (sparse_tot d l)
theorem ssib_cost {t : Tag} {i : Nat} : ∀ (d : Nat) (l : List W), Cost E (ssib t i d l) (2 * d * l.length + d)
  | 0, _ => Cost.pure.le
  | d + 1, l => by
    have := split_len l (2 ^ d) d
    simp only [ssib]
    split <;> refine ((sparse_cost d _).bind fun _ _ => (ssib_cost d _).bind fun _ _ => .pure).le ?_ <;> rw [Nat.mul_add 2, Nat.add_mul] <;> omega
theorem path_cost {t : Tag} {x : W} {i : Nat} : ∀ l : List W, Cost E (path t x i l) l.length
  | [] => .pure
  | _ :: l => (path_cost l).bind fun _ _ => .h
theorem ssib_ok {t : Tag} {i : Nat} {x : W} : ∀ (d : Nat) {l : List W} {r : W}, Ok E C (sparse t d l) r → l[i % 2 ^ d]? = some x →
    ∃ sb, Ok E C (ssib t i d l) sb ∧ sb.length = d ∧ Ok E C (path t x i sb) r
  | _, [], _, _, h2 => by simp at h2
  | 0, y :: l, r, h1, h2 => by
    simp only [sparse, ok_pure] at h1
    simp [Nat.mod_one] at h2
    exact ⟨[], ok_pure.mpr rfl, rfl, ok_pure.mpr (h2.symm.trans h1)⟩
  | d + 1, y :: l, r, h1, h2 => by
    simp only [sparse, ok_bind, ok_h] at h1
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    generalize y :: l = l at *
    have hm : i % 2 ^ (d + 1) = i % 2 ^ d + 2 ^ d * (i.testBit d).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ d) with e | e <;> simp [e]
    have hlt : i % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [hm] at h2
    cases hb' : i.testBit d <;> rw [hb'] at h2
    · obtain ⟨sb, k1, k2, k3⟩ := ssib_ok (i := i) (x := x) d ha (by rw [List.getElem?_take, ite_eq_left hlt]; simpa using h2)
      exact ⟨b :: sb, by simpa [ssib, hb'] using ⟨hb, k1⟩, by simp [k2], by simpa [path, k2, hb'] using ⟨_, k3, h1⟩⟩
    · obtain ⟨sb, k1, k2, k3⟩ := ssib_ok (i := i) (x := x) d hb (by rw [List.getElem?_drop]; simpa [Nat.add_comm] using h2)
      exact ⟨a :: sb, by simpa [ssib, hb'] using ⟨ha, k1⟩, by simp [k2], by simpa [path, k2, hb'] using ⟨_, k3, h1⟩⟩
theorem root_mk (G : Good E C) {t u : Tag} {i d : Nat} {x r em : W} {l m : List W} (he : Hs E C .em [] em) (hx : Hs E C u m x) (hu : u ≠ .em)
    (h1 : Ok E C (sparse t d l) r) (h2 : l[i]? = some x) (hi : i < 2 ^ d) :
    ∃ sb, Ok E C (ssib t i d l) sb ∧ Ok E C (Pos.root ⟨i, sb⟩ t d x) r ∧ Cost E (Pos.root ⟨i, sb⟩ t d x) (d + 1) := by
  obtain ⟨sb, k1, k2, k3⟩ := ssib_ok (i := i) d h1 (by rwa [Nat.mod_eq_of_lt hi])
  refine ⟨sb, k1, ?_, (Cost.h.bind fun _ _ => Cost.need.bind fun _ _ => path_cost sb).le⟩
  simp only [Pos.root, ok_bind, ok_need, ok_h]
  exact ⟨em, he, (), ⟨k2, hi, fun e => hu (G.hs hx (e ▸ he)).1⟩, k3⟩
theorem le_lg (n : Nat) : n + 1 ≤ 2 ^ lg (n + 1) := by
  have := Nat.lt_log2_self (n := 2 * (n + 1) - 1); rw [Nat.pow_succ] at this; unfold lg; omega
theorem lg_le {n : Nat} (h1 : n ≤ 2 ^ 60) : lg (n + 1) ≤ 64 :=
  Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr (by omega))
theorem sorted_len (l : List W) : (sorted l).length = l.length := (sorted_perm l).length_eq
theorem gaps_len (l : List W) : (gaps l).length = l.length + 1 := by simp [gaps, sorted_len]
theorem file_tot {l : List W} (h1 : l.length ≤ 2 ^ 60) : Tot E C (file l) (fun _ => True) (130 * (l.length + 1)) := by
  have := lg_le h1
  refine ((Tot.mapM (l := gaps l) (R := fun _ _ => True) fun _ _ => tot_h).bind (m := 128 * (l.length + 1) + 1) fun ls _ h2 => (sparse_tot _ ls).le ?_).le ?_
  · rw [← h2.len, gaps_len, sorted_len, List.length_map]; exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  · rw [gaps_len]; omega
theorem gap_ex {x hi : W} (h2 : x < hi) : ∀ (z : List W) (lo : W), lo < x → x ∉ z → ∃ g ∈ (lo :: z).zip (z ++ [hi]), g.1 < x ∧ x < g.2
  | [], lo, h1, _ => ⟨(lo, hi), by simp, h1, h2⟩
  | y :: z, lo, h1, h3 => by
    by_cases h4 : x < y
    · exact ⟨(lo, y), by simp, h1, h4⟩
    · have : x ≠ y := fun e => h3 (e ▸ List.mem_cons_self)
      obtain ⟨g, k1, k2⟩ := gap_ex h2 z y (by bv_omega) fun m => h3 (List.mem_cons_of_mem _ m)
      exact ⟨g, List.mem_cons_of_mem _ k1, k2⟩
theorem mem_ex {x hi : W} : ∀ (z : List W) (lo : W), x ∈ lo :: z → ∃ g ∈ (lo :: z).zip (z ++ [hi]), x = g.1
  | [], lo, h1 => ⟨(lo, hi), by simp, by simpa using h1⟩
  | y :: z, lo, h1 => by
    rcases List.mem_cons.mp h1 with h1 | h1
    · exact ⟨(lo, y), by simp, h1⟩
    · obtain ⟨g, k1, k2⟩ := mem_ex z y h1; exact ⟨g, List.mem_cons_of_mem _ k1, k2⟩
theorem gaps_out {x : W} {l : List W} (h4 : x ≠ 0) (h5 : x ≠ BitVec.allOnes 256) (h6 : x ∉ l) : ∃ g ∈ gaps l, decide (g.1 < swap x ∧ swap x < g.2) = true := by
  have a : swap x ≠ 0 := fun e => h4 (swap_inj (e.trans swap_zero.symm))
  have b : swap x ≠ -1 := fun e => h5 (swap_inj (e.trans swap_ones.symm))
  obtain ⟨g, k1, k2⟩ := gap_ex (x := swap x) (hi := -1) (by generalize swap x = y at b; bv_omega) (sorted (l.map swap)) 0 (by generalize swap x = y at a; bv_omega) fun m => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp (mem_sorted.mp m); exact h6 (swap_inj e ▸ hy)
  exact ⟨g, k1, decide_eq_true k2⟩
theorem gaps_in {x : W} {l : List W} (h6 : x ∈ l) : ∃ g ∈ gaps l, decide (swap x = g.1) = true :=
  let ⟨g, k1, k2⟩ := mem_ex (x := swap x) (hi := -1) (sorted (l.map swap)) 0 (List.mem_cons_of_mem _ (mem_sorted.mpr (List.mem_map_of_mem h6)))
  ⟨g, k1, decide_eq_true k2⟩
theorem file_runs {l : List W} : Runs E (file l) := (Tot.mapM (R := fun _ _ => True) fun _ _ => tot_h).runs.bind fun _ => (sparse_tot _ _).runs
theorem all2_get {β : Type} {R : α → β → Prop} : ∀ {l m}, All2 R l m → ∀ {i : Nat} {a}, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h1 => by simp at h1
  | _, _, .cons h1 _, 0, _, h3 => by cases h3; exact ⟨_, rfl, h1⟩
  | _, _, .cons _ h2, i + 1, _, h3 => all2_get h2 (i := i) h3
theorem find_idx {P : α × Nat → Bool} {l : List α} {a : α} {i : Nat} (h1 : l[i]? = some a) (h2 : P (a, i)) :
    ∃ g, l.zipIdx.find? P = some g ∧ l[g.2]? = some g.1 ∧ P g := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr h1, h2⟩)
  exact ⟨g, hg, List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hg), List.find?_some hg⟩
theorem idx_get {l : List W} {a : W} (h1 : a ∈ l) : l[l.idxOf a]? = some a ∧ l.idxOf a < l.length := by
  have := List.idxOf_lt_length_of_mem h1
  exact ⟨by rw [List.getElem?_eq_getElem this]; simp, this⟩
theorem sparse_q {t : Tag} : ∀ (d : Nat) (l : List W), Quiet E (sparse t d l)
  | d, [] => by rw [sparse_nil]; exact .h
  | 0, _ :: _ => .pure
  | d + 1, x :: l => by simp only [sparse]; exact (sparse_q d _).bind fun _ => (sparse_q d _).bind fun _ => .h
theorem words_le {k : Nat} : ∀ {B : List Blk}, (∀ b ∈ B, b.words.length ≤ k) → (B.flatMap (·.flatMap (·.2))).length ≤ B.length * k
  | [], _ => Nat.zero_le _
  | b :: B, h1 => by
    have := words_le (B := B) fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    have := h1 b List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; unfold Blk.words at *; omega
theorem unit_ge (B : List Blk) : 4096 * ((B.flatMap (·.flatMap (·.2))).length + B.length + 65536) ≤ unit c B :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 12 _))
end SparseTrees
end PrimeDesign
