import Ledger.PrunedValidator
import PrunedLedger.PlanLocality
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Ring
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {h : List Nat → Nat}

theorem front_len : ∀ d l, (front h d l).length = d
  | 0, _ => rfl
  | d + 1, l => by unfold front; split <;> simp [front_len d]
theorem front_nil : ∀ d, front h d [] = List.replicate d 0
  | 0 => rfl
  | d + 1 => by simp [front, front_nil d, List.replicate_succ]
theorem tree_nil' : ∀ d, tree h d [] = 0 | 0 => rfl | _ + 1 => rfl
theorem tree_succ' {d l} (hl : l ≠ []) :
    tree h (d + 1) l = h [tree h d (l.take (2 ^ d)), tree h d (l.drop (2 ^ d))] := by
  cases l with | nil => exact absurd rfl hl | cons => rfl
theorem froot_front : ∀ d l, l.length < 2 ^ d → froot h l.length (front h d l) = tree h d l
  | 0, l, hl => by rw [List.length_eq_zero_iff.1 (by omega : l.length = 0)]; rfl
  | d + 1, l, hl => by
    by_cases e : l = []
    · subst e; simp [front, froot, tree_nil']
    have : l.length ≠ 0 := fun z => e (List.length_eq_zero_iff.1 z)
    rw [tree_succ' e, front]; split
    · rw [froot, if_neg this, front_len, if_pos ‹_›, froot_front d l ‹_›, List.take_of_length_le (by omega),
        List.drop_of_length_le (by omega), tree_nil']
    · rw [froot, if_neg this, front_len, if_neg ‹_›, ← List.length_drop,
        froot_front d _ (by rw [List.length_drop]; omega)]
theorem close_front (x) : ∀ d l, l.length + 1 = 2 ^ d → close h x (front h d l) = tree h d (l ++ [x])
  | 0, l, hl => by rw [List.length_eq_zero_iff.1 (by omega : l.length = 0)]; rfl
  | d + 1, l, hl => by
    have := Nat.two_pow_pos d
    rw [tree_succ' (by simp), front, if_neg (by omega), close, close_front x d _ (by rw [List.length_drop]; omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
theorem push_front (x) : ∀ d l, l.length + 1 < 2 ^ d → push h x l.length (front h d l) = front h d (l ++ [x])
  | 0, l, hl => rfl
  | d + 1, l, hl => by
    rw [front, front, List.length_append, List.length_singleton]
    by_cases a : l.length + 1 < 2 ^ d
    · rw [if_pos (by omega), if_pos a, push, front_len, if_pos a, push_front x d l a]
    by_cases b : l.length + 1 = 2 ^ d
    · rw [if_pos (by omega), if_neg a, push, front_len, if_neg a, if_pos b, close_front x d l b,
        List.take_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega), front_nil]
    · rw [if_neg (by omega), if_neg a, push, front_len, if_neg a, if_neg b, ← List.length_drop,
        push_front x d _ (by rw [List.length_drop]; omega), List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega)]

theorem shown_snoc' (ch : Chain) (b) : shown P (ch ++ [b]) = shown P ch ++ blockActs (ch.length / P.E) b := by
  simp [shown, forms_snoc', blockActs, List.flatMap_map]
theorem block_y {y b a} (ha : a ∈ blockActs y b) : a.y = y ∧ ∃ Y ∈ b, a.e = Y.e := by
  simp only [blockActs, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨Y, hY, p, _, rfl⟩ := ha; exact ⟨rfl, Y, hY, rfl⟩
theorem F_snoc (ch : Chain) (b f) : F P (ch ++ [b]) f =
    F P ch f ++ if f = ch.length / P.E then (blockActs (ch.length / P.E) b).map (·.filed.2) else [] := by
  rw [F, shown_snoc', List.filter_append, List.map_append, F]; congr 1; split
  · rw [List.filter_eq_self.2 fun a ha => by simp [(block_y ha).1, *]]
  · rw [List.filter_eq_nil_iff.2 fun a ha => by simp [(block_y ha).1]; omega]; rfl
theorem acts_le (y b) : (blockActs y b).length ≤ (leaves b).length := by
  induction b with
  | nil => simp [blockActs]
  | cons Y b ih => simp [blockActs, leaves] at ih ⊢; omega
theorem F_size (hE : 0 < P.E) (ch : Chain) (hb : ∀ b ∈ ch, (leaves b).length ≤ P.ν) (f) :
    (F P ch f).length ≤ (min ch.length (f * P.E + P.E) - f * P.E) * P.ν := by
  induction ch using List.reverseRecOn with
  | nil => simp [F, shown, forms]
  | append_singleton ch b ih =>
    have ih := ih fun c hc => hb c (by simp [hc])
    have := acts_le (ch.length / P.E) b; have := hb b (by simp)
    rw [F_snoc, List.length_append, List.length_append, List.length_singleton]
    split
    · subst f
      have := Nat.div_add_mod' ch.length P.E; have := Nat.mod_lt ch.length hE
      rw [List.length_map, show min (ch.length + 1) (ch.length / P.E * P.E + P.E) - ch.length / P.E * P.E =
        (min ch.length (ch.length / P.E * P.E + P.E) - ch.length / P.E * P.E) + 1 by omega, Nat.succ_mul]
      omega
    · exact le_trans ih (Nat.mul_le_mul_right _ (by omega))
theorem F_late (ch : Chain) {f} (hf : ch.length / P.E < f) : F P ch f = [] := by
  rw [F, List.filter_eq_nil_iff.2]; · rfl
  intro a ha
  simp only [shown, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨x, hx, p, _, rfl⟩ := ha
  have : x.1 / P.E ≤ ch.length / P.E := Nat.div_le_div_right (forms_lt' hx).le
  simp; omega

theorem ep_step (hP : P.Ok) (n : Nat) : ep P (n + 1) ≤ n / P.E ∧ n / P.E ≤ (n + 1) / P.E ∧ (n + 1) / P.E ≤ n / P.E + 1 ∧
    (ep P (n + 1) ≠ ep P n → ep P (n + 1) = ep P n + 1 ∧ ep P (n + 1) = n / P.E) := by
  have hL := hP.L
  refine ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega), by rw [Nat.succ_div]; split <;> omega,
    fun ne => ?_⟩
  unfold ep at *
  have : n + 1 - 1 - P.L = (n - 1 - P.L) + 1 := by
    by_contra c; exact ne (by congr 1; omega)
  rw [this, Nat.succ_div] at ne ⊢
  split at ne
  · rename_i d
    rw [if_pos d]; refine ⟨rfl, ?_⟩
    have s : (n - 1 - P.L + 1) / P.E = (n - 1 - P.L) / P.E + 1 := by rw [Nat.succ_div, if_pos d]
    obtain ⟨k, hk⟩ := d
    rw [← s, hk, show n = P.L + P.E * k by omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hL,
      Nat.mul_div_cancel_left _ (by omega), Nat.zero_add]
  · omega

theorem pruned_step (hP : P.Ok) (ch : Chain) (b) (hl : ch.length + 1 < 2 ^ P.d') :
    summary P H (ch ++ [b]) = step P H (summary P H ch) b := by
  obtain ⟨e1, e2, e3, e4⟩ := ep_step hP ch.length
  have e5 : ch.length / P.E ≤ ch.length := Nat.div_le_self _ _
  have fs : ∀ e ≤ ch.length / P.E, files P H (ch ++ [b]) e = files P H ch e := fun e he =>
    List.map_congr_left fun f hf => by
      rw [F_snoc, if_neg (by have := List.mem_range.1 hf; omega), List.append_nil]
  have fr : (summary P H (ch ++ [b])).fr = (step P H (summary P H ch) b).fr := by
    simp only [summary, step, List.map_append, List.map_singleton]
    rw [← push_front _ _ _ (by simpa using hl)]; simp
  have fh : (summary P H (ch ++ [b])).fh = (step P H (summary P H ch) b).fh := by
    show _ = if ep P (ch.length + 1) = ep P ch.length then (summary P H ch).fh else push (H .hn) (tree (H .hn) P.d
      (file H (if ch.length / P.E = 0 then [] else F P ch (ch.length / P.E - 1)))) (ep P ch.length) (summary P H ch).fh
    simp only [summary, List.length_append, List.length_singleton, fs _ e1]
    split
    · rw [‹ep P (ch.length + 1) = _›]
    · have := e4 ‹_›
      rw [if_neg (by omega), this.1, files, List.range_succ, List.map_append, List.map_append, List.map_singleton,
        List.map_singleton, ← push_front _ _ _ (by simp; omega), show ch.length / P.E - 1 = ep P ch.length by omega]
      simp [files]
  have an : anchor P H (ch ++ [b]) = H .an [ep P (ch.length + 1),
      froot (H .nd) (ch.length + 1) (summary P H (ch ++ [b])).fr,
      froot (H .hn) (ep P (ch.length + 1)) (summary P H (ch ++ [b])).fh] := by
    rw [anchor, rt, hist, forest, forest, ← froot_front _ _ (by simpa using hl),
      ← froot_front _ _ (by simp [files]; omega)]
    simp [summary, files]
  rw [fr, fh] at an
  have ext : ∀ s t : St, s.h = t.h → s.F0 = t.F0 → s.F1 = t.F1 → s.ans = t.ans → s.fr = t.fr → s.fh = t.fh → s = t := by
    intro s t; cases s; cases t; simp +contextual
  refine ext _ _ (by simp [summary, step]) ?_ ?_ ?_ fr fh
  · show (if (ch ++ [b]).length / P.E = 0 then [] else F P (ch ++ [b]) ((ch ++ [b]).length / P.E - 1)) =
      if ¬ (ch.length + 1) / P.E = ch.length / P.E then F P ch (ch.length / P.E) ++
        (blockActs (ch.length / P.E) b).map (·.filed.2)
      else if ch.length / P.E = 0 then [] else F P ch (ch.length / P.E - 1)
    rw [List.length_append, List.length_singleton, F_snoc]
    by_cases t : (ch.length + 1) / P.E = ch.length / P.E
    · rw [if_neg (not_not.2 t), t]; split
      · rfl
      · rw [if_neg (by omega), List.append_nil]
    · rw [if_neg (by omega), if_pos t, show (ch.length + 1) / P.E - 1 = ch.length / P.E by omega, if_pos rfl]
  · show F P (ch ++ [b]) ((ch ++ [b]).length / P.E) = if ¬ (ch.length + 1) / P.E = ch.length / P.E then [] else
      F P ch (ch.length / P.E) ++ (blockActs (ch.length / P.E) b).map (·.filed.2)
    rw [List.length_append, List.length_singleton, F_snoc]
    by_cases t : (ch.length + 1) / P.E = ch.length / P.E
    · simp [t]
    · rw [if_neg t, if_pos t, F_late _ (by omega)]; rfl
  · show (((List.range ((ch ++ [b]).length + 1)).filter fun ℓ => (ch ++ [b]).length / P.E ≤ ep P ℓ + 1).map
        fun ℓ => (ℓ, anchor P H ((ch ++ [b]).take ℓ))) =
      List.filter (fun a => (ch.length + 1) / P.E ≤ ep P a.1 + 1)
      ((((List.range (ch.length + 1)).filter fun ℓ => ch.length / P.E ≤ ep P ℓ + 1).map
        fun ℓ => (ℓ, anchor P H (ch.take ℓ))) ++ [(ch.length + 1, H .an [ep P (ch.length + 1),
      froot (H .nd) (ch.length + 1) (step P H (summary P H ch) b).fr,
      froot (H .hn) (ep P (ch.length + 1)) (step P H (summary P H ch) b).fh])])
    rw [← an, List.length_append, List.length_singleton, List.range_succ (n := ch.length + 1), List.filter_append, List.map_append, List.filter_append, List.filter_map, List.filter_filter]
    congr 1
    · rw [List.filter_congr (q := fun ℓ => decide ((ch.length + 1) / P.E ≤ ep P ℓ + 1)) (l := List.range (ch.length + 1))
        (p := fun a => _ && _) fun l _ => by simp; omega]
      exact List.map_congr_left fun l hl => by
        rw [List.take_append_of_le_length (by have := List.mem_range.1 (List.mem_filter.1 hl).1; omega)]
    · simp only [List.filter_cons, List.filter_nil]; split
      · simp [List.take_of_length_le]
      · rfl

theorem run4_iff {y F0} : ∀ (as : List Shown) (pre : List Shown) (F1 : List Nat),
    (∀ f w, y ≤ f + 1 → (w ∈ (if f = y then F1 else if f + 1 = y then F0 else []) ↔ ∃ a ∈ pre, a.filed = (f, w))) →
    (∀ a ∈ as, a.y = y ∧ y ≤ a.e + 1) → (run4 y F0 F1 as ↔
      (as.Pairwise fun a b => a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2)) ∧
      ∀ a ∈ pre, ∀ b ∈ as, a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2))
  | [], _, _, _, _ => by simp [run4]
  | b :: as, pre, F1, hF, ha => by
    have hb := ha b (by simp)
    have ih := run4_iff (y := y) (F0 := F0) as (pre ++ [b]) (F1 ++ [b.filed.2]) (fun f w hf => by
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← hF f w hf]
      have : b.filed = (f, w) ↔ f = y ∧ w = b.filed.2 := by
        rw [Prod.ext_iff, show b.filed.1 = y from hb.1]; simp [eq_comm]
      rw [this]; split <;> simp [*]) fun a h => ha a (by simp [h])
    simp only [run4, Bool.and_eq_true, decide_eq_true_eq, ih, hF _ _ hb.2, hF (b.e + 1) _ (by omega),
      List.pairwise_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      refine ⟨⟨a4 b (.inr rfl), a3⟩, fun a h c hc => ?_⟩
      rcases hc with rfl | hc
      · exact ⟨a1 a h, a2 a h⟩
      · exact a4 a (.inl h) c hc
    · rintro ⟨⟨a1, a2⟩, a3⟩
      refine ⟨⟨fun a h => (a3 a h b (.inl rfl)).1, fun a h => (a3 a h b (.inl rfl)).2⟩, a2, fun a h c hc => ?_⟩
      rcases h with h | rfl
      · exact a3 a h c (.inr hc)
      · exact a1 c hc
theorem mem_F' {ch : Chain} {f w} : w ∈ F P ch f ↔ ∃ a ∈ shown P ch, a.filed = (f, w) := by
  simp [F, Shown.filed, and_assoc]

theorem pruned_check {pv ps} (ch : Chain) (b) (v : Valid P H pv ps ch) :
    Valid P H pv ps (ch ++ [b]) ↔ check P H pv ps (summary P H ch) b := by
  obtain ⟨⟨v1, v2, v3, v4⟩, v5⟩ := v
  have r : (∀ Y ∈ b, N2 P ch.length Y) → (N4 P (ch ++ [b]) ↔
      run4 (ch.length / P.E) (summary P H ch).F0 (summary P H ch).F1 (blockActs (ch.length / P.E) b)) := fun n => by
    rw [run4_iff _ (shown P ch), N4, shown_snoc', List.pairwise_append, and_iff_right v4]
    · intro f w hf; rw [← mem_F']; simp only [summary]; split
      · rw [‹f = _›]
      · split
        · rw [if_neg (by omega), show ch.length / P.E - 1 = f by omega]
        · rw [F_late _ (by omega)]
    · intro a ha; obtain ⟨y, Y, hY, e⟩ := block_y ha; exact ⟨y, e ▸ (n Y hY).2.1⟩
  have t : ∀ l ≤ ch.length, (ch ++ [b]).take l = ch.take l := fun l => List.take_append_of_le_length
  simp only [Valid, Rules, check, forms_snoc', List.forall_mem_append, List.forall_mem_map, List.length_append,
    List.length_singleton, List.mem_singleton, forall_eq, and_iff_right v2, and_iff_right v3]
  constructor
  · rintro ⟨⟨a1, a2, a3, a4⟩, -, a5⟩
    refine ⟨a1, a2, fun Y hY => ⟨(a3 Y hY).1, (a3 Y hY).2.1, (a3 Y hY).2.2, (Y.ℓ, anchor P H (ch.take Y.ℓ)), ?_, rfl,
      t _ (a3 Y hY).2.1.1 ▸ a5 Y hY⟩, (r fun Y hY => (a3 Y hY).2.1).1 a4⟩
    have := (a3 Y hY).2.1
    exact List.mem_map.2 ⟨Y.ℓ, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp; omega⟩, rfl⟩
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨⟨a1, a2, fun Y hY => ⟨(a3 Y hY).1, (a3 Y hY).2.1, (a3 Y hY).2.2.1⟩, (r fun Y hY => (a3 Y hY).2.1).2 a4⟩,
      fun x hx => ?_, fun Y hY => ?_⟩
    · rw [t _ (by have := (v3 x hx).2.1.1; have := forms_lt' hx; omega)]; exact v5 x hx
    · obtain ⟨-, n, -, a, ha, e, k⟩ := a3 Y hY
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      rw [t _ n.1, ← e]; exact k

theorem pruned_size (hP : P.Ok) (ch : Chain) (hb : ∀ b ∈ ch, (leaves b).length ≤ P.ν) :
    (summary P H ch).F0.length + (summary P H ch).F1.length ≤ (2 * P.E - 1) * P.ν ∧
    (summary P H ch).ans.length ≤ 2 * P.E ∧ (summary P H ch).fr.length + (summary P H ch).fh.length = 2 * P.d' := by
  have hE : 0 < P.E := by have := hP.L; omega
  have := Nat.div_add_mod' ch.length P.E; have := Nat.mod_lt ch.length hE
  refine ⟨?_, ?_, by simp [summary, front_len]; omega⟩
  · have a := (F_size hE ch hb (ch.length / P.E)).trans (Nat.mul_le_mul_right _ (show _ ≤ P.E - 1 by omega))
    have b := (F_size hE ch hb (ch.length / P.E - 1)).trans (Nat.mul_le_mul_right _ (show _ ≤ P.E by omega))
    rw [show 2 * P.E - 1 = P.E + (P.E - 1) by omega, Nat.add_mul]
    simp only [summary]; split
    · simp; omega
    · omega
  · simp only [summary, List.length_map]
    refine (List.Subperm.length_le (List.subperm_of_subset (l₂ := List.range' ((ch.length / P.E - 1) * P.E) (2 * P.E))
      (List.nodup_range.filter _) fun l hl => ?_)).trans (by simp)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hl
    have c : (ch.length / P.E - 1) * P.E ≤ l - 1 - P.L := (Nat.le_div_iff_mul_le hE).1 (Nat.sub_le_of_le_add hl.2)
    rw [List.mem_range'_1]; rw [Nat.sub_mul] at c ⊢; omega
end PrunedLedger
