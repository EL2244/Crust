import Vrf.Vole.Aes.Witness.Points
import Vrf.Vole.Aes.Proof.Numbers
/-! # Broken variants of the AES trees, and what the index does

Short commitments and equal keys at the leaves break the count. No case here shows that the count fails without the index or
with equal keys at the nodes: its proof uses them, at the step that `Index` states. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Finset Function Equiv Cipher Gadget Shape _root_.Vrf.Vole.Count

/-- With commitments of c ≤ 128 bits, some first message has 2^((128 - c)τ) points on all tables. So the recommended set fails
its bound with commitments of 14 bytes, and no set has fewer than 2^b points. -/
def Short : Prop := (∀ P : Params, P.Ok → Injective P.G.lift → P.c ≤ 128 → ∀ g σ,
    ∃ F, (2 ^ (128 - P.c)) ^ P.G.τ ≤ (pointSet (ops P) g σ F).ncard) ∧ ¬ At 9 112 112 122.5 ∧ ¬ At 9 112 136 111.9
/-- If the first two ciphers of the leaves are equal in each tree, the count fails, whatever the ciphers of the nodes are. -/
def EqualPads : Prop := ∀ P : Params, P.Ok → Injective P.G.lift → 128 ≤ P.c → ∀ E : Slot P.G → Perm Blk,
  (∀ i, E ⟨i, .inr 0⟩ = E ⟨i, .inr 1⟩) → ∀ W : ℝ, W < (2 ^ (256 - P.c)) ^ P.G.τ → ¬ Few P.G (Fin P.tl) Empty P.dm 4 P.R (cutAt P.c) E W
/-- A node reads the cipher of its tree and level at s + j. If two nodes of a level have one argument, their children on the
same side have different arguments. With no index, the tree from two zero seeds repeats four times. -/
def Index : Prop :=
  (∀ (P : Params) h ω σ i n j s, val (tables P h ω) (node P σ i n j s) = ω.1 (ω.2 σ (num (nodeAt i (n + 1)))) (s + idx j) + orth s) ∧
  (∀ (E : Perm Blk), ∀ n < 127, let T : Nodes (Fin 128) := fun _ p s => E (s + idx p) + orth s
    ∀ (p p' : Idx n) s s' b, p ≠ p' → s + idx p = s' + idx p' →
      kid T p s b + idx (Fin.snoc p b : Idx (n + 1)) ≠ kid T p' s' b + idx (Fin.snoc p' b : Idx (n + 1))) ∧
  ∀ (E : ℕ → Perm Blk) n (j j' : Idx n), (∀ t, 2 ≤ t.val → j t = j' t) →
    grown (fun n _ s => E n s + orth s) n j = grown (fun n _ s => E n s + orth s) n j'

theorem short_points (P : Params) (ok : P.Ok) (inj : Injective P.G.lift) (c : P.c ≤ 128) (g σ) :
    ∃ F, (2 ^ (128 - P.c)) ^ P.G.τ ≤ (pointSet (ops P) g σ F).ncard :=
  few_values P g σ ok inj c fun _ _ => ⟨univ, by simp, fun _ => mem_univ _⟩
theorem not_at {τ b c : ℕ} {B : ℝ} {P : Params} (ok : P.Ok) (s : Shares P.G τ b) (e : P.c = c)
    (h : ∀ g σ, ∃ F, (2 : ℝ) ^ B < (pointSet (ops P) g σ F).ncard) : ¬ At τ b c B := fun a => by
  have := inUse P _ _ ok (a P.G s _ e.ge) 0
  rw [Core.mass, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 ?_, ENNReal.toReal_one] at this
  swap; · exact fun ω _ => ⟨fun _ => Classical.arbitrary _, h _ _⟩
  exact this.not_gt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
theorem short : Short := by
  have lt {B : ℝ} {n m : ℕ} (h : B < n) (l : 2 ^ n ≤ m) : (2 : ℝ) ^ B < m :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two h).trans_le (by rw [Real.rpow_natCast]; exact_mod_cast l)
  refine ⟨short_points, ?_, ?_⟩
  · obtain ⟨P, ok, inj, s, e⟩ := params_exist (τ := 9) (b := 112) (c := 112) (by decide) (by decide)
    refine not_at ok s e fun g σ => (short_points P ok inj (by omega) g σ).imp fun F h => lt (n := 144) (by norm_num) ?_
    rwa [e, s.1, ← pow_mul] at h
  · obtain ⟨P, ok, inj, s, e⟩ := params_exist (τ := 9) (b := 112) (c := 136) (by decide) (by decide)
    refine not_at ok s e fun g σ => (chal_le_points P g σ).imp fun F h => lt (n := 112) (by norm_num) (le_trans (le_of_eq ?_) h)
    rw [Fintype.card_fun, Fintype.card_congr (Equiv.subtypeUnivEquiv fun p : P.G.Pos => ok.lead p.1), Fintype.card_sigma, ZMod.card]
    simp only [Fintype.card_fin, s.2]
    rw [Fin.sum_univ_eq_sum_range fun i => 112 / 9 + if i < 112 % 9 then 1 else 0, s.1]; rfl
theorem equalPads : EqualPads := fun P ok inj c E e W l few => by
  have key (k) : extend (address ok) E 1 (address ok k) = E k := (address ok).injective.extend_apply ..
  have ci := ciphers_ops ok (fun _ => Classical.arbitrary _) (extend (address ok) E 1, fun _ => 1) 0
  simp only [Perm.one_apply, key] at ci
  have small {α β : Type} [Fintype α] (f : α → β) : ∃ A : Finset β, #A ≤ Fintype.card α ∧ ∀ y x, f x = y → y ∈ A :=
    ⟨univ.image f, card_image_le, fun _ x e => mem_image.2 ⟨x, mem_univ _, e⟩⟩
  obtain ⟨A, a, m⟩ := small fun (x : Bits (Fin (P.c - 128))) (k : Fin P.c) => if h : k.val < 128 then 0 else x ⟨k - 128, by omega⟩
  generalize tables P _ _ = g at ci
  have zero (i j s) (k : Fin P.c) (hk : k.val < 128) : com (ops P) g (0 : Dg) i j s k = 0 :=
    (congrFun (ci.2 i j s) k).trans (by beta_reduce; rw [e, blk_self]; exact (congrFun (if_pos hk) _).trans rfl)
  obtain ⟨F, hF⟩ := few_values P g 0 ok inj (k := P.c - 128) (by have := ok.short; omega) fun i j =>
    ⟨A, a.trans_eq (by simp), fun s => m _ (fun k => com (ops P) g (0 : Dg) i j s ⟨k + 128, by omega⟩) (funext fun k => by
      split
      · next hk => exact (zero i j s k hk).symm
      · next hk => exact congrArg _ (Fin.ext (Nat.sub_add_cancel (not_lt.1 hk))))⟩
  rw [show 128 - (P.c - 128) = 256 - P.c by omega] at hF
  exact (few _ _ _ _ _ ci F).not_gt (l.trans_le (by exact_mod_cast hF))
theorem index : Index := by
  refine ⟨fun P h ω σ i n j s => by rw [node, val_map, val_under], fun E n hn => ?_, fun E n => ?_⟩
  · intro T p p' s s' b ne e h
    refine ne (funext fun t => ?_)
    have d : s + s' = idx p + idx p' := by linear_combination e + blk_self s' - blk_self (idx p)
    have x : idx (Fin.snoc p b : Idx (n + 1)) + idx (Fin.snoc p' b : Idx (n + 1)) = idx p + idx p' := funext fun k => by
      simp only [idx, Pi.add_apply]
      rcases lt_trichotomy k.val (n + 1) with c | c | c
      · simp [c, c.le, Fin.snoc]
      · simp [c, Fin.snoc, CharTwo.add_self_eq_zero]
      · simp [c.not_ge, c.le.not_gt]
    simp only [kid, T, e] at h
    have z : s + s' = 0 := by
      rcases f2 b with rfl | rfl
      · refine orth_one_zero ?_
        rw [orth_add]; simp only [zero_smul, add_zero] at h
        linear_combination h - x + d + blk_self (orth s') + blk_self (idx (Fin.snoc p' 0 : Idx (n + 1)))
      · refine orth_zero ?_
        rw [orth_add]; simp only [one_smul] at h
        linear_combination h - x - d + blk_self (orth s') + blk_self s' + blk_self (idx (Fin.snoc p' 1 : Idx (n + 1)))
          - blk_self (idx p + idx p')
    have := congrFun (eq_of_add (d ▸ z)) ⟨t, by omega⟩
    simpa [idx, t.2] using this
  · induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro j j' h
      rw [grown, grown, ih (Fin.init j) (Fin.init j') fun t ht => h t.castSucc ht, kid, kid]
      cases n with
      | zero => simp [grown]
      | succ n => rw [h (Fin.last _) (by simp)]
theorem broken : Short ∧ EqualPads ∧ Index := ⟨short, equalPads, index⟩
end Vrf.Vole.Aes
