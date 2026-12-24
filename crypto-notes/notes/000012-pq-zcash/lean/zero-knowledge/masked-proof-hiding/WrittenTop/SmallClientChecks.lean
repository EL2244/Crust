import WrittenTop.SmallClientDefs
/-! The small program passes the format check and the census of pads, in all seven formats. -/
open Finset
set_option maxRecDepth 100000
namespace TowerProofs.ReferenceVerifier.SmallClient
open IndexMaps SlotProgramsModel Fmt WeightExact PadCensus
attribute [local irreducible] instFintypeQ
def formAt (i : ℕ) : List (ℕ × ℕ × Q) := if 0 < i ∧ i < 942 then [(place (i - 1), 0, 1)] else []
theorem ofFn_getD {α : Type} (n : ℕ) (f : ℕ → α) (s d) : (tab n f).getD s d = if s < n then f s else d := by
  simp only [tab, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; split_ifs <;> rfl
theorem form_eq (i) : prog.z12.form.getD i [] = formAt i := by
  refine (ofFn_getD 942 (fun i => if i = 0 then [] else [(place (i - 1), 0, (1 : Q))]) i []).trans ?_
  unfold formAt; split_ifs <;> first | omega | rfl
theorem sel_fn {k} (l : k < 4) : KL.sel prog.z12 k = tab 33823 (reads k) := by
  have e (P : Prog) : KL.sel P 0 = P.sa ∧ KL.sel P 1 = P.sb ∧ KL.sel P 2 = P.sc ∧ KL.sel P 3 = P.sx := ⟨rfl, rfl, rfl, rfl⟩
  interval_cases k; exacts [(e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2]
theorem sel_eq {k} (l : k < 4) (s) : (KL.sel prog.z12 k).getD s 0 = reads k s := by
  rw [sel_fn l, ofFn_getD]
  split_ifs with a; rfl
  simp only [reads]; split_ifs <;> omega
theorem cls_eq : ∀ s, prog.z12.cls.getD s 0 = if s < 12 then 8192 else 0 := fun s => by
  show ((Array.replicate 13 8192).setIfInBounds 12 0).getD s 0 = _
  by_cases a : s < 13
  · revert s; decide +kernel
  · rw [if_neg (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]; rfl
theorem view_eq (i) (l : i < 128) : (prog.z12.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i) := (ofFn_getD 128 (fun i => Q.of (2 ^ i)) i 0).trans (if_pos l)
theorem leaf_of {g i j} (l : j < 28) (a : ((fmt g).padsT 32768).lw i = 32768 + 3 * j) (b : ((fmt g).padsT 32768).lw (i + 1) = 32768 + 3 * j + 1) :
    Leaf (fmt g) prog.z12 ((fmt g).padsT 32768) i (i + 1) := by
  have c : ((fmt g).padsT 32768).lp i (i + 1) = 32768 + 3 * j + 2 := congrArg (· + 2) a
  have r : ∀ k < 3, reads k (33792 + j) = reads 3 (32768 + 3 * j + k) := fun k m => by simp only [reads]; split_ifs <;> omega
  simp only [Leaf, a, b, c, sel_eq (show 0 < 4 by omega), sel_eq (show 1 < 4 by omega), sel_eq (show 2 < 4 by omega), sel_eq (show 3 < 4 by omega), cls_eq]
  refine ⟨show _ < 2 ^ 20 by omega, show _ < 2 ^ 20 by omega, show _ < 2 ^ 20 by omega, 33792 + j, by simp; omega, show _ < 33823 by omega, by rw [r 2 (by omega)], .inl ⟨?_, ?_⟩⟩
  exacts [by rw [r 0 (by omega)]; rfl, by rw [r 1 (by omega)]]
theorem prog_ok (g) (TB) : (kl (fmt g)).OK prog.z12 (clms (fmt g) TB) TB := by
  refine ⟨rfl, by simp only [kl, fmt]; decide, ⟨show 4 ≤ 4 + g by omega, show 14 * 2 ^ g ≤ 2 ^ (4 + g) by rw [pow_add]; omega⟩, Nat.zero_le _, fun f t m => ?_,
    ⟨show 33823 ≤ 2 ^ 20 by omega, cls_eq 12, fun s l => ?_⟩, fun _ m => by cases m⟩
  · rw [form_eq, formAt] at m
    split_ifs at m with a; swap; cases m
    obtain rfl := List.mem_singleton.mp m
    rw [if_neg (by simp only [place]; omega), if_pos (by simp only [place]; omega)]
    show _ < 29; simp only [place]; omega
  · simp only [KL.up, cls_eq]; revert s; decide
instance (f q X R nv n k t gq gf) : Decidable (Num f q X R nv n k t gq gf) := by unfold Num; infer_instance
instance up_dec (f) : ∀ k nv r s, Decidable (Up f k nv r s)
  | _, _, [], [] => by unfold Up; infer_instance
  | _, _, _ :: r, p :: s => by unfold Up; have := up_dec f p.k p.nv r s; infer_instance
  | _, _, [], _ :: _ => isFalse id
  | _, _, _ :: _, [] => isFalse id
/-- the format check -/
theorem good {g} (l : g < 7) (TB) : GoodT (fmt g) prog TB ((fmt g).padsT 32768) (11 + 4) (level (cert0 g 0)) (level (cert0 g 1)) (((cert g).drop 2).map level)
    (cert0 g 0) (cert0 g 1) ((cert g).drop 2) := by
  refine ⟨?_, ?_, ⟨rfl, prog_ok g TB⟩, ?_, ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, ?_, ⟨form_eq 0, fun k => ?_⟩, fun _ m => (by cases m), ?_⟩, ?_, ?_, ?_, fun _ m => by cases m⟩,
    fun i m => leaf_of (j := 3 - i) (by omega) ?_ ?_, fun j m => ?_⟩
  · revert g; decide +kernel
  · revert g; decide +kernel
  · revert g; decide +kernel
  · revert g; decide +kernel
  · by_cases a : k < 4
    · rw [sel_fn a, tab, Array.size_ofFn]; exact le_rfl
    · rw [KL.sel, List.getD_eq_default _ _ (by simpa using a)]; exact Nat.zero_le _
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.two_pow_pos _, fun _ m => by cases m⟩
  · intro s; simp only [KL.up, cls_eq]; revert s; decide
  · intro q m; obtain rfl := List.mem_singleton.mp m; exact ⟨Nat.zero_le _, dvd_zero _, (by decide : 0 + 2 ^ lg 0 ≤ 2 ^ 20)⟩
  · exact le_of_eq (congrArg (· + g) (by decide : lg 14 = 4))
  · revert g i; decide +kernel
  · revert g i; decide +kernel
  · have m : j < g + 15 := m
    have e : ∀ x, 4096 ≤ x → ((fmt g).padsT 32768).lw x = 32768 + (3 * (4 + (x - 4096) / 2) + x % 2) := fun x a => congrArg _ (if_pos a)
    have k : kpT (fmt g) (11 + 4) j = 4096 + 2 * (g + 15 - 1 - j) := rfl
    exact leaf_of (j := 4 + (g + 15 - 1 - j)) (by omega) (by rw [e _ (by omega)]; omega) (by rw [e _ (by omega)]; omega)
theorem sides {g} (l : g < 7) : (11 + 4 ≤ (fmt g).sp ∧ 13 ≤ 15 ∧ lg ((fmt g).gg + max (fmt g).sp (19 + (fmt g).gg + 11)) ≤ 64 ∧ 0 < 11) ∧
    (lzOK (fmt g) (cert0 g 0).k (brev (fmt g).sp 33820) ∧ 33820 < 2 ^ (fmt g).sp) ∧ ((cert0 g 0).nv ≤ 21 ∧ (cert0 g 0).t ≤ 63 ∧ (fmt g).sp = 20) ∧
    (cert0 g 0).n ≤ 2 ^ 24 := by revert g; decide +kernel
/-- the pad slots that a run uses, in order -/
noncomputable def used (g : ℕ) : List ℕ := let f := fmt g
  (PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f 11) (fun k => kpT f (11 + 4) (k + 4)) (f.gg + 11) 0 ++
    PadCensus.iL (k1L f + k2S f 11) 13 (f.gg + 11) (fun k => ktL f 11 13 k + k2S f 11) (kpT f (11 + 4)) ++ [])).map (f.padsT 32768).lw
/-- one pass over a list of slots; bit s of m marks slot 2^15 + s as taken -/
def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | s :: l, m => decide (32768 ≤ s ∧ s < 33704 ∧ (s < 32852 → (s - 32768) % 3 ≠ 2)) && !m.testBit (s - 32768) && fresh l (m ||| 2 ^ (s - 32768))
theorem fresh_ok : ∀ l m, fresh l m = true → l.Nodup ∧ ∀ s ∈ l, (32768 ≤ s ∧ s < 33704 ∧ (s < 32852 → (s - 32768) % 3 ≠ 2)) ∧ m.testBit (s - 32768) = false
  | [], _, _ => ⟨.nil, fun _ a => by cases a⟩
  | s :: l, m, h => by
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨a, b⟩ := fresh_ok l _ h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at b
    refine ⟨List.nodup_cons.mpr ⟨fun e => by simpa using (b s e).2.2, a⟩, fun t e => ?_⟩
    rcases List.mem_cons.mp e with rfl | e; exacts [h.1, ⟨(b t e).1, (b t e).2.1⟩]
theorem used_ok (g) (l : g < 7) : (used g).Nodup ∧ ∀ s ∈ used g, 32768 ≤ s ∧ s < 33704 ∧ (s < 32852 → (s - 32768) % 3 ≠ 2) :=
  (fresh_ok _ 0 (by revert g; decide +kernel)).imp_right fun h s a => (h s a).1
def adv (n : ℕ) : Bool := n / 4096 < 8107
def word (n : ℕ) : ℕ := n / 4096 - 7168
def role (u : List ℕ) (n : ℕ) : ℕ := if word n = 936 then 1 else if word n = 937 then 2 else u.idxOf (word n + 32768) + 3
def prod (n : ℕ) : Option (ℕ × ℕ) := if word n = 938 ∨ word n < 84 ∧ word n % 3 = 2 then some (place (word n - 2), place (word n - 1)) else none
theorem place_mod (s) : place s % 4096 = 20 := by unfold place; omega
theorem place_div (s) : place s / 4096 = 7168 + s := by unfold place; omega
theorem word_place (s) : word (place s) = s := by rw [word, place_div]; omega
theorem fw_place (s) : fw 14 29 adv (place s) = true ↔ s < 939 := by
  simp only [fw, adv, place_mod, place_div, Bool.and_eq_true, decide_eq_true_eq]; omega
theorem rd_eq' {k} (l : k < 4) (s) : fm prog.z12 k s = formAt (reads k s) ∧
    PadCensus.rd prog.z12 14 29 adv k s = if 0 < reads k s ∧ reads k s < 940 then some (place (reads k s - 1)) else none := by
  have : fm prog.z12 k s = formAt (reads k s) := by rw [← sel_eq l, ← form_eq]; rfl
  refine ⟨this, ?_⟩
  rw [PadCensus.rd, this, formAt]
  by_cases a : 0 < reads k s ∧ reads k s < 942
  · rw [if_pos a]
    split_ifs with b
    · rw [List.find?_cons_of_pos (by exact (fw_place (reads k s - 1)).mpr (by omega))]; rfl
    · rw [List.find?_cons_of_neg fun e => by have := (fw_place _).mp e; omega]; rfl
  · rw [if_neg a, if_neg (by omega)]; rfl
theorem census_of {P : Prog} (hf : P.form.getD 0 [] = []) (hr : ∀ {k}, k < 4 → ∀ s, fm P k s = formAt (reads k s) ∧
      PadCensus.rd P 14 29 adv k s = if 0 < reads k s ∧ reads k s < 940 then some (place (reads k s - 1)) else none)
    (hv : ∀ i < 128, (P.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) (hc : P.cls.getD 0 0 = 8192) (hn : P.ns = 33823) {u : List ℕ} (ok : u.Nodup ∧ ∀ s ∈ u, 32768 ≤ s ∧ s < 33704 ∧ (s < 32852 → (s - 32768) % 3 ≠ 2)) {sp nx : ℕ} (e : 16 ≤ sp ∧ nx ≤ 32768) :
    cenB P 14 29 adv (role u) prod sp 33820 nx u = true := by
  have := Nat.pow_le_pow_right two_pos e.1
  simp only [cenB, Bool.and_eq_true, List.all_eq_true, List.mem_range, hf]
  refine ⟨⟨rfl, fun s _ => ?_⟩, fun x m => ?_⟩
  · simp only [slot, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨fun k a => ?_, ?_⟩, fun a => ?_⟩
    · rw [(hr a s).2, (hr a s).1, formAt]
      by_cases b : 0 < reads k s ∧ reads k s < 940
      · rw [if_pos b, if_pos (by omega)]
        simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, and_self, true_and]
        exact hv
      · rw [if_neg b, Option.all_none]
    · rw [(hr (show 0 < 4 by omega) s).2, (hr (show 1 < 4 by omega) s).2, (hr (show 2 < 4 by omega) s).2, hc, hn]
      by_cases a : 33792 ≤ s ∧ s < 33820
      · obtain ⟨j, rfl⟩ : ∃ j, s = 33792 + j := ⟨s - 33792, by omega⟩
        have r : ∀ k < 3, reads k (33792 + j) = 3 * j + k + 1 := fun k m => by rw [reads, if_neg (by omega), if_pos a, Nat.add_sub_cancel_left]
        rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        simp only [decide_eq_true_eq, prod, role, word_place, Nat.add_sub_cancel]
        refine ⟨if_neg (by omega), if_neg (by omega), if_pos (by omega), by omega, by omega, ?_⟩
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · by_cases b : s = 33820
        · have r : ∀ k < 3, reads k s = 937 + k := fun k m => by rw [reads, if_neg (by omega), if_neg a, if_pos b]
          rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
          simp [prod, role, word_place, b]
        · have r : ∀ k < 3, ¬ (0 < reads k s ∧ reads k s < 940) := fun k m => by
            rw [reads, if_neg (show k ≠ 3 by omega), if_neg a, if_neg b]; split_ifs <;> omega
          rw [if_neg (r 0 (by omega)), if_neg (r 1 (by omega)), if_neg (r 2 (by omega))]; simpa using b
    · rw [(hr (show 3 < 4 by omega) s).2, if_neg]
      rw [reads, if_pos rfl, if_neg (show ¬ (32768 ≤ s ∧ _) by omega)]; split_ifs <;> omega
  · obtain ⟨s, i⟩ := x
    obtain ⟨a, e⟩ := List.mem_zipIdx' m
    obtain ⟨b, c, d⟩ := ok.2 s (e ▸ List.getElem_mem a)
    have r : reads 3 s = s - 32767 := by rw [reads, if_pos rfl, if_pos ⟨b, c⟩]
    rw [(hr (show 3 < 4 by omega) s).2, r, if_pos (by omega)]
    simp only [decide_eq_true_eq, Option.any_some, prod, role, word_place]
    refine ⟨by omega, if_neg (by omega), ?_⟩
    rw [if_neg (by omega), if_neg (by omega), show s - 32767 - 1 + 32768 = s by omega, e, ok.1.idxOf_getElem]
/-- the census of pads -/
theorem census {g} (l : g < 7) : cenB prog.z12 14 29 adv (role (used g)) prod 20 33820 (2 ^ (11 + 4)) (used g) = true :=
  census_of (form_eq 0) rd_eq' view_eq (cls_eq 0) rfl (used_ok g l) ⟨by omega, by omega⟩
end TowerProofs.ReferenceVerifier.SmallClient
