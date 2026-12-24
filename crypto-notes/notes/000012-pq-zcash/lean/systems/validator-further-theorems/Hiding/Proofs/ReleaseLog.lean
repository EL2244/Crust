import Hiding.Proofs.ReleaseInduction
import Hiding.Proofs.ReleaseReads
import Hiding.Proofs.BodyTests
import Acceptance.AcceptanceProofs.GroundRounds
/-! What a finished release left in the log; its sheaves. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ReleaseLog
open CallFormat
variable {α : Type} {g : Log}
theorem ran_chain {a n y} {e : Ans → Q α} : ∀ k i f r c p d o, (chainQ a n e k i f r c p d).Ran g y → ∃ z, gbGo g a k i f r c p d o = some z ∧ (Q.ask z.1 n e).Ran g y
  | 0, _, _, _, _, _, _, _, h => ⟨_, rfl, h⟩
  | k + 1, _, _, _, _, _, _, _, ⟨_, u, _, h⟩ => (ran_chain k _ _ _ _ _ _ _ h).imp fun _ => .imp_left fun v => by rw [gbGo, u]; exact v
theorem zb_of {i : Fin 7} {a : Ans} (h : val (a 0).1 % 2 ^ bts i = 0) : zbits i a := by
  have := (a 0).2
  unfold zbits
  generalize (a 0).1 = s at *
  rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨w, s⟩⟩⟩ <;> simp at this
  have e := (by decide +kernel : ∀ w : Byte, (w.1 % 16 = 0 → w.1 &&& 240 = w) ∧ (w.1 % 4 = 0 → w.1 &&& 252 = w)) w
  have := x.2; have := y.2
  simp only [val, bts, Fin.ext_iff (a := i)] at h
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_eq_true, beq_iff_eq]
  change _ % 2 ^ (if i.1 = 6 then _ else _) = _ at h
  split_ifs at h ⊢ <;> exact ⟨⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩, by first | exact e.1 (by omega) | exact e.2 (by omega)⟩
theorem ran_tries {b ask y Y M} {co : Fin 2 → Option Str} {e : _ → Q α} {P : ℕ → Fin 2 → Ans → Prop} (h : ∀ no k t, (ask no k t).Ran g y → ∃ a, P no k a ∧ (t a).Ran g y)
    (z : ¬ (e none).Ran g y) (x : co 0 = none → ∀ v ∈ co 1, v = Y) : ∀ f no k, no + f = M → (∀ v ∈ co k, v = Y) → (tries b ask (fun k _ => co k) e f no k).Ran g y →
    ∃ no < M, ∃ k a, P no k a ∧ val (a 0).1 % 2 ^ b = 0 ∧ co k = some Y ∧ (e (some (no, lnk a, Y))).Ran g y
  | 0, _, _, _, _, r => (z r).elim
  | f + 1, no, k, l, u, r => by
    obtain ⟨a, p, r⟩ := h _ _ _ r
    by_cases q : val (a 0).1 % 2 ^ b = 0
    swap; · exact ran_tries h z x f (no + 1) k (by omega) u (by rwa [if_pos q] at r)
    rw [if_neg (· q)] at r
    cases c : co k <;> simp only [c] at r
    · split_ifs at r
      exacts [(z r).elim, ran_tries h z x f (no + 1) 1 (by omega) (x ((by omega : k = 0) ▸ c)) r]
    · exact u _ c ▸ ⟨no, by omega, k, a, p, q, c, r⟩
theorem out_mix (b a) {n} (l : n ≤ 32704) : (mix (some b) a).out n 1 = b.out n 1 := congrArg (List.take _) (List.flatMap_congr fun i m => by
  have := List.mem_range.1 m
  rw [mix, if_neg fun e => by have := congrArg Fin.val e; simp at this; omega]; rfl)
theorem rdz_mix (b a) : rdz (mix (some b) a) = rdz b := by rw [rdz, rdz, out_mix _ _ le_rfl]
variable (d : Rz) (A : Fin 7 → Fin 2 → Ans) (p : List Str → Bool) (w0 : List Str)
def Cn (j : ℕ) : List Str := ((List.finRange 7).take j).foldl (fun l i => l ++ [rdz (A i (if p (l ++ [rdz (A i 0)]) then 0 else 1))]) []
def Wn : ℕ → List Str
  | 0 => w0
  | j + 1 => d.nxt (.ofNat 7 j) (Wn j) (Cn A p (j + 1))
attribute [local irreducible] H sheaf tries rdz in
theorem ran_rounds {tag y} (hd : 16 < d.hd.length) (y0 : y ≠ []) (r : (rounds d tag (fun i k => some (A i k)) (fun i cs k _ => (some (rdz (A i k))).filter fun v => p (cs ++ [v])) .done
    (List.finRange 7) w0 (zero 32) [] [] []).Ran g y) : ∃ (a : ℕ → Ans) (no : ℕ → ℕ), let s := fun j => sheaf j (no j) (Wn d A p w0 j) 2 0
    (∀ j < 7, no j < 2 ^ 32 ∧ p (Cn A p (j + 1))) ∧ Cn A p 7 = (List.range 7).map (rdz ∘ a) ∧
    y = d.fin ((List.range 7).flatMap fun j => tlZ d.o j (s j)) ((List.range 7).flatMap fun j => le 4 (no j)) (Cn A p 7) ∧
    ∀ st, (∀ j < 7, sl st (60 * j) 60 = (H (s j)).take 60) → ∃ u, rnds g d.hd st d.o [] 7 = some u ∧ u.1.map (·.ans) = (List.range 7).map a := by
  let R := fun i (s : Str × Str × Str) => (rounds d tag (fun i k => some (A i k)) (fun i cs k _ => (some (rdz (A i k))).filter fun v => p (cs ++ [v])) .done
    ((List.finRange 7).drop i) (Wn d A p w0 i) s.1 s.2.1 s.2.2 (Cn A p i)).Ran g y
  have : ∀ i s, ∃ no a, i < 7 → R i s → let t := tlZ d.o i (sheaf i no (Wn d A p w0 i) 2 0); (no < 2 ^ 32 ∧ p (Cn A p (i + 1))) ∧ Cn A p (i + 1) = Cn A p i ++ [rdz a] ∧
      (∃ z, gb g 4 rQ (d.hd ++ s.1 ++ s.2.1 ++ t) = some z ∧ g z.1 = some a ∧ zbits i a) ∧ R (i + 1) (lnk a, s.2.1 ++ t, s.2.2 ++ le 4 no) := fun i s => by
    by_cases h : i < 7 ∧ R i s
    swap; · exact ⟨0, default, fun u v => (h ⟨u, v⟩).elim⟩
    obtain ⟨l, r⟩ := h
    lift i to Fin 7 using l
    have e := (by decide : ∀ n : Fin 7, (List.finRange 7).drop n = n :: (List.finRange 7).drop (n + 1) ∧ (List.finRange 7).take (n + 1) = (List.finRange 7).take n ++ [n] ∧ Fin.ofNat 7 n = n) i
    have c : Cn A p (i + 1) = Cn A p i ++ [rdz (A i (if p (Cn A p i ++ [rdz (A i 0)]) then 0 else 1))] := by rw [Cn, e.2.1, List.foldl_append]; rfl
    simp only [R, e.1] at r
    obtain ⟨no, u, k, a, ⟨z, z1, z2, z3⟩, v, w, r⟩ := ran_tries (Y := rdz (A i (if p (Cn A p i ++ [rdz (A i 0)]) then 0 else 1)))
      (P := fun no k a => ∃ z, gb g 4 rQ (d.hd ++ s.1 ++ s.2.1 ++ tlZ d.o i (sheaf i no (Wn d A p w0 i) 2 0)) = some z ∧ g z.1 = some a ∧ (Play.clear z.1 a = a → a = mix (A i k) a))
      (fun _ _ _ h => let ⟨z, u, a, v, w, x⟩ := ran_chain _ _ _ _ _ _ _ [] h; ⟨a, ⟨z, u, v, fun c => w _ rfl fun _ => c⟩, x⟩) (by exact y0.symm)
      (fun h v m => by rw [if_neg (by simpa using h)]; exact (Option.some.inj (Option.filter_eq_some_iff.1 m).1).symm) _ 0 0 (Nat.zero_add _)
      (fun v m => by obtain ⟨⟨⟩, m⟩ := Option.filter_eq_some_iff.1 m; rw [if_pos m]) r
    obtain ⟨w, w'⟩ := Option.filter_eq_some_iff.1 w
    have t := gb_tail z1 roles.2.2.2 (by simp; omega) (by simp [tlZ])
    have : rdz a = _ := (congrArg rdz (z3 (clear_iff (i := i) (by rw [show z.1[127]! = (z.1.drop 64)[63]! by simp, t]; simp [tlZ, le]) i.2 (zb_of v)))).trans ((rdz_mix ..).trans (Option.some.inj w))
    refine ⟨no, a, fun _ _ => ⟨⟨u.trans_le (Nat.pow_le_pow_right two_pos (by unfold bts; split <;> omega)), c ▸ w'⟩, this ▸ c, ⟨z, z1, z2, zb_of v⟩, ?_⟩⟩
    simp only [R, Wn, e.2.2, c]; exact r
  choose N F h using this
  let S : ℕ → Str × Str × Str := Nat.rec (zero 32, [], []) fun i s => (lnk (F i s), s.2.1 ++ tlZ d.o i (sheaf i (N i s) (Wn d A p w0 i) 2 0), s.2.2 ++ le 4 (N i s))
  have run : ∀ i ≤ 7, R i (S i) := fun i => by induction i with
    | zero => exact fun _ => r
    | succ i ih => exact fun l => (h i _ l (ih (by omega))).2.2.2
  replace h := fun i l => h i _ l (run i l.le)
  have e : ∀ i ≤ 7, Cn A p i = (List.range i).map (rdz ∘ fun i => F i (S i)) ∧ (S i).2 = ((List.range i).flatMap fun j => tlZ d.o j (sheaf j (N j (S j)) (Wn d A p w0 j) 2 0),
      (List.range i).flatMap fun j => le 4 (N j (S j))) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ i ih =>
      intro l
      obtain ⟨u, v⟩ := ih (by omega)
      simp only [List.range_succ, List.map_append, List.flatMap_append, List.flatMap_singleton, ← u, ← (Prod.mk.inj v).1, ← (Prod.mk.inj v).2]
      exact ⟨(h i l).2.1, rfl⟩
  refine ⟨fun i => F i (S i), fun i => N i (S i), fun j l => (h j l).1, (e 7 le_rfl).1, ?_, fun st u => ?_⟩
  · rw [← (Prod.mk.inj (e 7 le_rfl).2).1, ← (Prod.mk.inj (e 7 le_rfl).2).2]; exact Eq.symm (run 7 le_rfl)
  suffices ∀ i ≤ 7, qs st d.o i = (S i).2.1 ∧ ∃ u, rnds g d.hd st d.o [] i = some u ∧ u.1.map (·.ans) = ((List.range i).map fun i => F i (S i)) ∧ u.2.1 = (S i).1 from
    (this 7 le_rfl).2.imp fun _ x => ⟨x.1, x.2.1⟩
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | succ i ih =>
    intro l
    obtain ⟨q, v, v1, v2, v3⟩ := ih (by omega)
    obtain ⟨z, z1, z2, z3⟩ := (h i l).2.2.1
    have q' : qs st d.o (i + 1) = (S (i + 1)).2.1 := by rw [qs, q, qd, ← sl, u i l, ← List.append_assoc (List.take _ _)]; rfl
    rw [List.append_assoc, List.append_assoc] at z1
    exact ⟨q', _, by rw [rnds, v1, Option.bind_some, q', v3]; erw [z1]; rw [Option.bind_some, z2, Option.bind_some, if_pos z3], by simp [List.range_succ, v2], rfl⟩
/-! Sheaves. -/
theorem two_nil {a : Str} (l : a.length = 64) (t i) : two t i a [] = two t i a (zero 64) := by simp [two, frame, l, zero]
def nw (i : ℕ) (w : List Str) : ℕ → ℕ → Str
  | 0, p => w.getD p (zero 64)
  | h + 1, p => if p * 2 ^ (h + 1) < w.length then H (sheaf i 0 w h p) else zero 64
variable {i : ℕ} {w : List Str} (lw : ∀ s ∈ w, s.length = 64)
attribute [local irreducible] H two
include lw
theorem nw_len : ∀ h p, (nw i w h p).length = 64
  | 0, p => by rw [nw, List.getD_eq_getElem?_getD]; cases e : w[p]?; exacts [zero_len _, lw _ (List.mem_of_getElem? e)]
  | h + 1, p => by rw [nw]; split; exacts [H_len _, zero_len _]
theorem sheaf_eq (no) : ∀ h p, 2 * p * 2 ^ h < w.length → sheaf i no w h p = two 31 (shw i h + if h = 0 then 0 else no) (nw i w h (2 * p)) (nw i w h (2 * p + 1))
  | 0, p, l => by
    have : w[2 * p]! = nw i w 0 (2 * p) := by simp [nw, show 2 * p < w.length by omega]
    rw [sheaf, this, nw.eq_1 _ _ (2 * p + 1), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, if_pos rfl, (shw i 0).add_zero, shw, Nat.zero_add 1, Nat.one_mul (2 ^ 32)]
    cases w[2 * p + 1]?
    exacts [two_nil (nw_len lw _ _) .., rfl]
  | h + 1, p, l => by
    rw [sheaf, nw, nw, if_pos l, if_neg h.succ_ne_zero]
    split
    exacts [rfl, two_nil (H_len _) ..]
theorem sh_eq {b : GP} {x : Stmt} {j} (l : j < w.length ∧ x.g % 8 = j) (c : H (b.c x i) = w[j]!) (s : b.sib i = sibOf i w j) :
    b.sh x i 3 = sheaf i (b.no i) w 2 0 ∧ ∀ h, (b.sib i h).length = 64 := by
  have t : ∀ h < 3, x.g.testBit h = j.testBit h := fun h u => by rw [← l.2, show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true u, Bool.true_and]
  have e : ∀ h, sibOf i w j h = nw i w h (j / 2 ^ h ^^^ 1) := fun h => by cases h; exacts [by rw [pow_zero, Nat.div_one]; rfl, rfl]
  have j8 : j < 8 := by omega
  have k : ∀ h < 3, H (b.sh x i h) = nw i w h (j / 2 ^ h) → b.sh x i (h + 1) = sheaf i (if h = 2 then b.no i else 0) w h (j / 2 ^ (h + 1)) := fun h u v => by
    have := (by decide : ∀ j < 8, ∀ h < 3, (if j.testBit h then j / 2 ^ h ^^^ 1 else j / 2 ^ h) = 2 * (j / 2 ^ (h + 1)) ∧
      (if j.testBit h then j / 2 ^ h else j / 2 ^ h ^^^ 1) = 2 * (j / 2 ^ (h + 1)) + 1 ∧ 2 * (j / 2 ^ (h + 1)) * 2 ^ h ≤ j) j j8 h u
    rw [GP.sh, v, s, e, t h u, ← apply_ite (nw i w h), ← apply_ite (nw i w h), this.1, this.2.1, sheaf_eq lw _ _ _ (by omega)]
    congr 2
    split_ifs <;> omega
  have k0 := k 0 (by omega) (c.trans (by simp [nw, l.1]))
  have k1 := k 1 (by omega) (by rw [k0, if_neg (by omega), nw, if_pos (by omega)])
  have k2 := k 2 (by omega) (by rw [k1, if_neg (by omega), nw, if_pos (by omega)])
  exact ⟨k2.trans (by rw [if_pos rfl, show j / 2 ^ (2 + 1) = 0 by omega]), fun h => by rw [s, e, nw_len lw]⟩
omit lw
theorem flat_at {β : Type} {f : β → List Str} {N k} (u : k < N) : ∀ (l : List β) j (v : j < l.length), (∀ z ∈ l, (f z).length = N) → (l.flatMap f)[N * j + k]! = (f l[j])[k]!
  | a :: l, 0, _, h => by simp [List.getElem?_append_left (u.trans_eq (h a (.head _)).symm)]
  | a :: l, j + 1, v, h => by
    have := flat_at u l j (Nat.lt_of_succ_lt_succ v) fun z m => h z (.tail _ m)
    simp only [List.getElem!_eq_getElem?_getD, List.flatMap_cons, List.getElem_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by rw [h a (.head _), Nat.mul_succ]; omega), h a (.head _), ← this, Nat.mul_succ, Nat.add_right_comm, Nat.add_sub_cancel]
end ByteValidator.ReleaseLog
