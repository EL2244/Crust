import Vrf.Vole.AesHide.Proof.Quantum.Plan
import Vrf.Vole.AesHide.Proof.Shape
import Vrf.Vole.AesHide.Proof.Meet
import Vrf.Vole.AesHide.Proof.Counts
/-! # The simulator's calls of AES-128 seldom meet a hidden entry of its own proof -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange

section Tree
variable {Z H : Type} {V : Z → Type} (g : (z : Z) → V z) (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H))
def pre {β : Type} {n t : ℕ} (h : t ≤ n) (f : Fin (n + 1) → β) : Fin (t + 1) → β := fun k => f (k.castLE (Nat.succ_le_succ h))
theorem mem_regrowTree : ∀ n hid sib, ∀ e ∈ trace g (regrowTree T n hid sib), ∃ t, ∃ h : t < n, ∃ q, q ≠ pre h.le hid ∧
    e ∈ trace g (T t q (val g (regrowTree T t (pre h.le hid) (pre h.le sib)) q))
  | 0, _, _ => fun _ h => nomatch h
  | n + 1, hid, sib => fun e h => by
    simp only [regrowTree, split, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all, trace_ite] at h
    rcases h with ⟨p, h⟩ | h
    · split at h
      · cases h
      · rename_i ne; exact ⟨n, Nat.lt_succ_self _, p, fun a => ne (congrArg some a), h⟩
    · obtain ⟨t, ht, q, a, b⟩ := mem_regrowTree n _ _ e h
      exact ⟨t, ht.trans (Nat.lt_succ_self _), q, a, b⟩
theorem regrow_zero (hid q : Idx 0) (h : q ≠ hid) (sib) : val g (regrowTree T 0 hid sib) q = sib 0 := if_neg h
/-- Below the top, an opened node does not read one of the siblings. -/
theorem regrow_free (n : ℕ) (hid q : Idx (n + 1)) : ∃ l, ∀ sib sib', (∀ u ≠ l, sib u = sib' u) →
    val g (regrowTree T (n + 1) hid sib) q = val g (regrowTree T (n + 1) hid sib') q := by
  rw [← Fin.snoc_init_self q]
  by_cases a : Fin.init q = Fin.init hid
  · exact ⟨0, fun s s' h => by
      rw [val_regrow_succ, val_regrow_succ, if_pos a, if_pos a, h _ (Fin.last_pos.ne')]⟩
  · refine ⟨Fin.last _, fun s s' h => ?_⟩
    have : Fin.init s = Fin.init s' := funext fun k => h _ (Fin.castSucc_lt_last k).ne
    rw [val_regrow_succ, val_regrow_succ, if_neg a, if_neg a, this]
end Tree

variable {P : Params}
/-- The calls of AES-128 in a simulated proof: at inner nodes, leaves and labels. -/
abbrev Spot (P : Params) := (Σ p : P.G.Inner, Idx p.2) ⊕ (Σ p : Block P, Idx (P.G.n p.1)) ⊕ P.G.E × Fin 2
def Spot.slot : Spot P → Slot P | .inl p => .inl p.1 | .inr (.inl p) => .inr (.inl p.1) | .inr (.inr e) => .inr (.inr e)
def lvl (ω : Ω P) (σ : Dg) (c : P.G.Chal) (o : Open P) (i : Fin P.G.τ) {t : ℕ} (h : t ≤ P.G.n i) : Idx t → Blk :=
  val (tab ω) (regrowTree (node P σ i) t (pre h (part c i)) (pre h fun k => o ⟨i, k⟩))
def Spot.Ok (c : P.G.Chal) : Spot P → Prop
  | .inl p => p.2 ≠ pre p.1.2.2.le (part c p.1.1) | .inr (.inl p) => p.2 ≠ part c p.1.1 | _ => True
def Spot.pos (ω : Ω P) (m : Made P) : Spot P → Blk
  | .inl p => lvl ω m.σ m.c m.o p.1.1 p.1.2.2.le p.2 + idx p.2
  | .inr (.inl p) => lvl ω m.σ m.c m.o p.1.1 le_rfl p.2 + idx p.2
  | .inr (.inr e) => m.v.lab e.1
variable (ω : Ω P) (s : P.St) (w : Bits P.S.Wit)

theorem mem_under {σ a x e} (h : e ∈ trace (tab ω) (under (P := P) σ a x)) :
    Hi σ e.1 ∨ e.1 = .inr (.inl (ω.2.2 σ (num a), true, x)) := by
  rw [under, trace_bind, List.mem_append] at h
  rcases h with h | h
  · obtain rfl := List.mem_singleton.1 h; exact .inr rfl
  · exact .inl (hi_aes _ _ _ e h)
theorem spot_recover (x i c) : let m := made ω s w x i c; ∀ e ∈ trace (tab ω) ((ops P).recover m.σ m.π),
    Hi m.σ e.1 ∨ ∃ a : Spot P, a.Ok c ∧ e.1 = .inr (.inl (m.key a.slot, true, a.pos ω m)) := by
  intro m e h
  have hc : m.π.later.c = c := (made_later ω s w x i c).2.2.1
  have key := made_key ω s w x i c
  have r := (trace_recover (π := m.π) (val_regrow (tab ω) m.σ ..)).1
  have lb := (trace_labels (π := m.π) (val_regrow (tab ω) m.σ ..)).2
  have lb' : m.v.lab = _ := (made_note ω s w x i c).symm.trans ((val_note (tab ω) _ _).trans lb)
  rw [r, List.mem_append, List.mem_append, hc] at h
  rw [hc] at lb'
  rcases h with h | h | h
  · obtain ⟨y, h⟩ := (mem_trace_all _ _).1 h
    replace h : e ∈ trace (tab ω) ((ops P).hash m.σ _ y (m.v.lab y)) := lb' ▸ h
    simp only [ops, trace_bind, trace_pure, List.nil_append, List.mem_append] at h
    rcases h with h | h
    · exact (mem_under ω h).imp_right fun h => ⟨.inr (.inr (y, 1)), trivial, by rw [Spot.slot, key]; exact h⟩
    · exact (mem_under ω h).imp_right fun h => ⟨.inr (.inr (y, 0)), trivial, by rw [Spot.slot, key]; exact h⟩
  · obtain ⟨y, h⟩ := (mem_trace_allD _ _).1 h
    rw [trace_ite] at h
    split at h
    · cases h
    rename_i ne
    have h : e ∈ trace (tab ω) (leaf P m.σ y.1 y.2 (lvl ω m.σ c m.o y.1 le_rfl y.2)) := h
    simp only [leaf, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all] at h
    rcases h with ⟨n, h⟩ | h
    · exact (mem_under ω h).imp_right fun h => ⟨.inr (.inl ⟨⟨y.1, n.succ⟩, y.2⟩), ne, by rw [Spot.slot, key]; exact h⟩
    · exact (mem_under ω h).imp_right fun h => ⟨.inr (.inl ⟨⟨y.1, 0⟩, y.2⟩), ne, by rw [Spot.slot, key]; exact h⟩
  · replace h := (mem_trace_allD _ _).1 ((trace_regrow (tab ω) m.σ c m.o).subst h)
    obtain ⟨y, h⟩ := h
    obtain ⟨t, ht, q, ne, h⟩ := mem_regrowTree _ _ _ _ _ e h
    rw [node, trace_map] at h
    exact (mem_under ω h).imp_right fun h => ⟨.inl ⟨⟨y, ⟨t, ht⟩⟩, q⟩, ne, by rw [Spot.slot, key]; exact h⟩

theorem card_Spot : 2 * card (Spot P) ≤ nvHide P := by
  have geo : ∀ n : ℕ, ∑ t : Fin n, 2 ^ (t.val + 1) ≤ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega
  have a : card (Σ p : P.G.Inner, Idx p.2) ≤ ∑ i, 2 ^ (P.G.n i + 1) := by
    simp only [Fintype.card_sigma, card_Idx]; rw [Fintype.sum_sigma]; exact sum_le_sum fun i _ => geo _
  have b : card (Σ p : Block P, Idx (P.G.n p.1)) = ∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 1) := by
    simp only [Fintype.card_sigma, card_Idx]; rw [Fintype.sum_sigma]; simp [mul_comm]
  have c : ∑ i, 2 ^ (P.G.n i + 2) * (blocks P i + 2) =
      2 * (∑ i, 2 ^ (P.G.n i + 1) + ∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 1)) := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [card_sum, card_prod, Fintype.card_fin, nvHide]
  omega

theorem idx_top {q hid : Idx 0} (h : q ≠ hid) : idx q + idx hid = num 1 := by
  have : q 0 = hid 0 + 1 := Vrf.Vole.F2_ne fun a => h (funext fun k => by rw [Fin.fin_one_eq_zero k]; exact a)
  funext b
  by_cases e : b.val < 1
  · obtain rfl : b = 0 := Fin.ext (by simpa using e)
    show q 0 + hid 0 = 1
    rw [this, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · have : Nat.testBit 1 b = false := by
      obtain ⟨k, hk⟩ : ∃ k, b.val = k + 1 := ⟨b - 1, by omega⟩
      rw [hk]; simp [Nat.testBit_succ]
    simp [idx, num, e, this]
theorem lvl_nudge {σ c} {o : Open P} {i t} (h : t ≤ P.G.n i) {p : P.G.Pos} (y) (hp : p.1 = i → t < p.2) :
    lvl ω σ c (o + Pi.single p y) i h = lvl ω σ c o i h := by
  unfold lvl; congr 2; funext k
  simp only [pre, Pi.add_apply]
  rw [Pi.single_eq_of_ne, add_zero]
  rintro rfl
  have := hp rfl; have := k.2; simp at *; omega
/-- An opened node with its index is the hidden argument of its level. -/
theorem lvl_le (h1 : w ∘ .inl ≠ num 1) (σ c i) {t} (h : t ≤ P.G.n i) {q : Idx t} (ne : q ≠ pre h (part c i)) :
    mean (unif (Open P × P.S.Draws)) (fun x => ind (lvl ω σ c x.1 i h q + idx q =
      w ∘ .inl + above P.G x.1 i (t + 1) + idx (pre h (part c i)))) ≤ 1 / 2 ^ 128 := by
  cases t with
  | zero =>
    refine (mean_le _ fun x _ => (ind_neg fun a => h1 ?_).le).trans zero_le
    have e : above P.G x.1 i 1 = x.1 ⟨i, 0⟩ := by
      rw [above, sum_eq_single 0 (fun b hb n => (n (Fin.ext (by simpa using hb))).elim) (by simp)]
    rw [lvl, regrow_zero _ _ _ _ ne, e] at a
    rw [← idx_top ne]
    have a : x.1 ⟨i, 0⟩ + idx q = _ := a
    linear_combination (exp := 1) -a + blk_add_self (idx (pre h (part c i))) - 2 * blk_add_self (idx (pre h (part c i)))
  | succ t =>
    obtain ⟨l, hl⟩ := regrow_free (tab ω) (node P σ i) t (pre h (part c i)) q
    refine le_trans (mean_mono _ fun x _ => ind_mono fun a => ?_) (mean_shift
      (fun x : Open P × P.S.Draws => lvl ω σ c x.1 i h q + above P.G x.1 i (t + 2)) (nudge ⟨i, l.castLE (Nat.succ_le_succ h)⟩)
      (fun y x => ?_) (w ∘ .inl + idx q + idx (pre h (part c i))))
    · linear_combination (exp := 1) a + blk_add_self (above P.G x.1 i (t + 2)) - blk_add_self (idx q)
    · rw [nudge_fst, above_single, if_pos ⟨rfl, l.2⟩, ← add_assoc]
      congr 2
      refine hl _ _ fun u hu => ?_
      simp only [pre, Pi.add_apply]
      rw [Pi.single_eq_of_ne, add_zero]
      intro a
      exact hu (Fin.ext (congrArg (fun y : P.G.Pos => y.2.val) a))

/-- A call of the simulator meets the hidden argument or the hidden answer under its key, for the cipher E. -/
def Struck (E : Blk → Equiv.Perm Blk) (m : Made P) (r : Rest P) : Prop :=
  ∃ a : Spot P, a.Ok m.c ∧ (a.pos ω m = m.arg a.slot ∨ E (m.key a.slot) (a.pos ω m) = m.ans r a.slot)
theorem made_σ (x i c) : (made ω s w x i c).σ = ω.1 (.salt s) := rfl
theorem arg_hit (h0 : w ∘ .inl ≠ 0) (h1 : w ∘ .inl ≠ num 1) (plan i c) (a : Spot P) (ok : a.Ok c) :
    mean (unif (Open P × P.S.Draws)) (fun x => ind (a.pos ω (made ω s w (plan, x) i c) = (made ω s w (plan, x) i c).arg a.slot)) ≤
      1 / 2 ^ 128 := by
  rcases a with p | p | e <;> simp only [Spot.pos, Spot.slot, Made.arg, Made.seed, made_o, made_c, made_δ, made_σ]
  · exact lvl_le ω w h1 _ c _ _ ok
  · exact lvl_le ω w h1 _ c _ le_rfl ok
  · exact (mean_le _ fun _ _ => (ind_neg fun h => h0 (left_eq_add.1 h)).le).trans zero_le
theorem ans_hit (E : Blk → Equiv.Perm Blk) (plan i c) (a : Spot P) :
    (mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r =>
      ind (E ((made ω s w (plan, x) i c).key a.slot) (a.pos ω (made ω s w (plan, x) i c)) =
        (made ω s w (plan, x) i c).ans (fill (made ω s w (plan, x) i c).unseen r) a.slot)) ≤ 1 / 2 ^ 128 := by
  rcases a with p | p | e
  · simp only [Spot.slot, Made.ans, mean_const, made_key, Spot.pos, made_o, made_c, made_σ]
    refine le_trans (mean_mono _ fun x _ => ind_mono fun a => ?_) (mean_shift
      (fun x : Open P × P.S.Draws => (made ω s w (plan, x) i c).node p.1 + E (ω.2.2 (ω.1 (.salt s)) (num (addr P (.inl p.1))))
        (lvl ω (ω.1 (.salt s)) c x.1 p.1.1 p.1.2.2.le p.2 + idx p.2)) (nudge ⟨p.1.1, p.1.2.succ⟩) (fun t x => ?_) 0)
    · exact (congrArg _ a).trans (blk_add_self _)
    · simp only [Made.node, Made.seed, leanHidden, made_o, made_c, made_δ, nudge_fst]
      rw [above_single, if_neg fun a => lt_irrefl _ a.2, add_zero, Pi.add_apply, Pi.single_eq_same,
        lvl_nudge _ _ _ fun _ => Nat.lt_succ_self _]; abel
  · refine mean_le _ fun x _ => ?_
    generalize made ω s w (plan, x) i c = m
    exact le_trans (mean_mono _ fun r _ => ind_mono Eq.symm) (fill_block _ (.inl p.1) _)
  · refine mean_le _ fun x _ => ?_
    generalize made ω s w (plan, x) i c = m
    exact le_trans (mean_mono _ fun r _ => ind_mono Eq.symm) (fill_block _ (.inr e) _)
theorem struck_le (h0 : w ∘ .inl ≠ 0) (h1 : w ∘ .inl ≠ num 1) (E plan i c) :
    (mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r =>
      ind (Struck ω E (made ω s w (plan, x) i c) (fill (made ω s w (plan, x) i c).unseen r))) ≤ nvHide P / 2 ^ 128 := by
  have a1 := arg_hit ω s w h0 h1 plan i c
  have a2 := ans_hit ω s w E plan i c
  have hc : ∀ x, (made ω s w (plan, x) i c).c = c := fun _ => rfl
  obtain ⟨m, hm⟩ : ∃ m : Open P × P.S.Draws → Made P, ∀ x, made ω s w (plan, x) i c = m x := ⟨_, fun _ => rfl⟩
  simp only [hm] at a1 a2 hc ⊢
  rw [← mean_unif_prod fun y : (Open P × P.S.Draws) × Rest P => ind (Struck ω E (m y.1) (fill (m y.1).unseen y.2))]
  refine (mean_exists_le _ _ (ε := 1 / 2 ^ 128 + 1 / 2 ^ 128) fun a => ?_).trans ?_
  swap
  · rw [← two_mul, ← mul_assoc, mul_one_div, mul_comm]
    exact ENNReal.div_le_div_right (by exact_mod_cast card_Spot) _
  simp only [hc]
  by_cases ok : a.Ok c
  swap
  · exact (mean_le _ fun _ _ => (ind_neg fun h => ok h.1).le).trans zero_le
  refine (mean_mono _ fun y _ => (ind_mono And.right).trans (ind_or_le _ _)).trans ?_
  rw [mean_add]
  refine add_le_add ((mean_unif_prod _).le.trans ?_) ((mean_unif_prod _).le.trans (a2 a))
  simpa only [mean_const] using a1 a ok
end Vrf.Vole.Cipher
