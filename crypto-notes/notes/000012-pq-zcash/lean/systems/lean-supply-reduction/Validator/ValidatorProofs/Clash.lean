import Validator.ValidatorProofs.GFmt
import Validator.ValidatorProofs.Masks
/-! The law of clear; labels of G that repeat or were seen before. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.CallFormat
open TapeTheorems ByteValidator.Core SealLevels
theorem retract {A X : Type} [Fintype A] [Nonempty A] [AddCommGroup X] (e : A ≃ X) {c : A → A} {C : X → X} (ec : ∀ a, e (c a) = C (e a))
    (h : ∀ x y, C (C x + (y - C y)) = C x) (f : A → ℝ) :
    (U A).E (fun a => ind (c a = a) * f a) = (U A).P (fun a => c a = a) * (U A).E fun a => f (c a) := by
  let m := fun a b => e.symm (C (e a) + (e b - C (e b)))
  have i : ∀ a b, m (m a b) (m b a) = a := fun a b => by simp only [m, e.apply_symm_apply, h]; simp
  rw [E_inv (s := fun z => (m z.1 z.2, m z.2 z.1)) (fun z => Prod.ext (i _ _) (i _ _)), ← Law.E_mul]
  refine Law.E_congr _ fun a => Eq.trans (Law.E_congr _ fun b => ?_) (Law.E_mul' _ _ _)
  have k : c (m a b) = m a b ↔ c b = b := by
    rw [← e.injective.eq_iff, ← e.injective.eq_iff (a := c b), ec, ec]; simp only [m, e.apply_symm_apply, h, left_eq_add, sub_eq_zero]; exact eq_comm
  by_cases x : c b = b
  · rw [ind_pos x, ind_pos (k.2 x)]; simp only [m, ← ec, x, sub_self, add_zero, e.symm_apply_apply]
  · rw [ind_neg x, ind_neg (mt k.1 x), zero_mul, zero_mul]
def kap (x : Pt) (z : Fin 512 × Fin 64) (b : Byte) : Byte :=
  if z.1 ≠ 0 then b else if z.2.1 < 2 then 0 else if z.2.1 = 2 then b &&& (if x[127]! = 7 then 240 else 252) else b
theorem byt_clear (x a z) : byt (Game.clear x a) z = kap x z (byt a z) := by
  unfold byt Game.clear kap
  have := (a z.1).2
  split_ifs <;> simp [*]
def bytE : Ans ≃ (Fin 512 × Fin 64 → Byte) := (Equiv.piCongrRight fun _ => wdE 64).trans (Equiv.curry _ _ _).symm
theorem clear_law (x : Pt) (f : Ans → ℝ) : (U Ans).E (fun a => ind (Game.clear x a = a) * f a) =
    (U Ans).P (fun a => Game.clear x a = a) * (U Ans).E fun a => f (Game.clear x a) :=
  retract bytE (C := fun y z => kap x z (y z)) (fun a => funext (byt_clear x a)) (fun a b => funext fun z => by
    simp only [kap, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> simp [masks.1]) f
theorem clear_iff {x : Pt} {a : Ans} {i} (h : x[127]! = Fin.ofNat 256 (i + 1)) (lt : i < 7) (z : zbits i a) : Game.clear x a = a := by
  refine bytE.injective (funext fun ⟨j, k⟩ => (byt_clear x a _).trans ?_)
  simp only [zbits, Bool.and_eq_true, beq_iff_eq] at z
  show _ = byt a _
  unfold kap
  by_cases u : j = 0
  · subst u
    rw [if_neg (by simp), h]
    rcases k with ⟨_ | _ | _ | k, l⟩
    exacts [z.1.1.symm, z.1.2.symm, by interval_cases i <;> first | exact (masks.2.2 _).2 z.2 | exact (masks.2.2 _).1 z.2, rfl]
  · exact if_pos u
theorem clear_few (x : Pt) : (U Ans).P (fun a => Game.clear x a = a) ≤ 1 / 2 ^ 18 := by
  refine le_trans (Law.P_mono _ fun a e => ?_) (((P_unif _).trans (Pr_slice (σ := fun i : Fin 3 => (0, i.castAdd 61))
    (fun _ _ e => Fin.castAdd_injective _ _ (Prod.mk.inj e).2) fun y => val (List.ofFn y) % 2 ^ 18 = 0)).trans_le ((Pr_low (by norm_num)).trans_eq (by norm_num)))
  have k := fun z => (byt_clear x a z).symm.trans (congrArg (byt · z) e)
  have k0 : 0 = byt a (0, 0) := k (0, 0)
  have k1 : 0 = byt a (0, 1) := k (0, 1)
  have k2 := masks.2.1 (byt a (0, 2)) (by
    have := k (0, 2)
    rw [kap, if_neg (by simp), if_neg (by decide), if_pos (by decide)] at this
    split_ifs at this; exacts [.inl this, .inr this])
  show ((byt a (0, 0)).1 + 256 * ((byt a (0, 1)).1 + 256 * ((byt a (0, 2)).1 + 256 * 0))) % 2 ^ 18 = 0
  rw [← k0, ← k1]
  simp only [Fin.val_zero]; omega
theorem lnk_law (k : Str) : (U Ans).P (lnk · = k) ≤ 1 / 2 ^ 256 := by
  refine le_trans (Law.P_mono _ fun a e => ?_) (((P_unif _).trans (Pr_slice (σ := fun i : Fin 32 => (0, i.natAdd 32))
    (fun _ _ e => Fin.natAdd_injective _ _ (Prod.mk.inj e).2) fun y => List.ofFn y = k)).trans_le ((Pr_str k).trans_eq (by norm_num)))
  exact (slice_eq (a 0).1 (o := 32) (n := 32) (a 0).2.ge).symm.trans ((List.take_of_length_le (lnk_len a).le).trans e)
variable {T : ℕ} (ask : List Ans → Pt)
noncomputable def flds (g : Log) (q : Pt) : Finset Str := insert ((if h : ∃ p y, g p = some y ∧ (q.drop 8).take 32 = lab y then h.choose else []).drop 112 ++
  (q.drop 48).take 16) ([8, 48, 52, 64, 80, 84, 96].map fun o => (q.drop o).take 32).toFinset
noncomputable def seen (j : Fin T) (ω : Run Ans T) : Finset Str :=
  univ.biUnion fun i : Fin T => (if i ≤ j then flds (Core.tab ask ω j) (pt ask ω i) else ∅) ∪ if i < j then {lab (ω i)} else ∅
def Clean (ω : Run Ans T) : Prop := ∀ j, lab (ω j) ∉ seen ask j ω ∧ lnk (ω j) ∉ seen ask j ω
theorem clean_le : (U (Run Ans T)).P (¬ Clean ask ·) ≤ 18 * T ^ 2 / 2 ^ 256 := by
  have few : ∀ j (ω : Run Ans T), #(seen ask j ω) ≤ T * 9 := fun j ω => (card_biUnion_le_card_mul _ _ 9 fun i _ => (card_union_le _ _).trans
    (Nat.add_le_add (b := 8) (d := 1) (by split_ifs; exacts [(card_insert_le _ _).trans (Nat.succ_le_succ (List.toFinset_card_le _)), Nat.zero_le _])
      (by split_ifs <;> simp))).trans_eq (by simp)
  have one : ∀ f : Ans → Str, (∀ k, (U Ans).P (f · = k) ≤ 1 / 2 ^ 256) → ∀ j (ω : Run Ans T), (U Ans).P (f · ∈ seen ask j ω) ≤ T * 9 * (1 / 2 ^ 256) :=
    fun f u j ω => (Law.P_mono _ fun a x => ⟨_, x, rfl⟩).trans ((Law.P_exists _ (seen ask j ω) fun k a => f a = k).trans
      ((sum_le_card_nsmul _ _ _ fun k _ => u k).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast few j ω) (by positivity)))))
  refine (Law.P_mono _ fun ω h => ?_).trans ((union (fun j ω a => lab a ∈ seen ask j ω ∨ lnk a ∈ seen ask j ω) (fun j ω ω' e => ?_) fun j ω =>
    (Law.P_or _ _ _).trans (add_le_add (one lab (fun k => (P_unif _).trans_le (lab_law k)) j ω) (one lnk lnk_law j ω))).trans_eq ?_)
  · exact (not_forall.1 h).imp fun _ x => by rwa [not_and_or, not_not, not_not] at x
  · rw [show seen ask j ω = seen ask j ω' from congrArg univ.biUnion (funext fun i => ?_)]
    rw [e.tab]
    congr 1 <;> split_ifs with l
    exacts [by rw [(e.mono l).pt], rfl, by rw [e i l], rfl]
  · rw [sum_const, card_fin, nsmul_eq_mul]; ring
variable {ask} {ω : Run Ans T} (h : Clean ask ω)
theorem tab_ne {n n' p} (l : n ≤ n') (h : Core.tab ask ω n p ≠ none) : Core.tab ask ω n' p = Core.tab ask ω n p := by
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [e, tab_mono l e]
include h
theorem Clean.inj (n) : Inj (Core.tab ask ω n) := fun p p' y y' a b e => by
  obtain ⟨j, -, rfl, rfl, -⟩ := tab_src a
  obtain ⟨j', -, rfl, rfl, -⟩ := tab_src b
  have k : ∀ i j : Fin T, lab (ω j) = lab (ω i) → ¬ i < j := fun i j e l =>
    (h j).1 (mem_biUnion.2 ⟨i, mem_univ _, mem_union_right _ (by rw [if_pos l]; exact mem_singleton.2 e)⟩)
  rw [le_antisymm (not_lt.1 (k _ _ e)) (not_lt.1 (k _ _ e.symm))]
theorem Clean.ord : Ord (Core.tab ask ω T) fun p q => ∀ n, Core.tab ask ω (n + 1) q ≠ none → Core.tab ask ω n p ≠ none := by
  have key : ∀ {p y q}, Core.tab ask ω T p = some y → (∀ j' : Fin T, Core.tab ask ω (j' + 1) q ≠ none →
      lab y ∈ flds (Core.tab ask ω j') q ∨ lnk y ∈ flds (Core.tab ask ω j') q) → ∀ n, Core.tab ask ω (n + 1) q ≠ none → Core.tab ask ω n p ≠ none := by
    intro p y q a k n b
    obtain ⟨_, b⟩ := Option.ne_none_iff_exists'.1 b
    obtain ⟨j', -, rfl, rfl, a'⟩ := tab_src a
    obtain ⟨j, l, rfl, rfl, b'⟩ := tab_src b
    rcases lt_or_ge j' j with x | x
    · rw [tab_mono (by omega : j'.1 + 1 ≤ n) (tab_new a')]; nofun
    · have m := fun s (u : s ∈ flds (Core.tab ask ω j') (pt ask ω j)) => (mem_biUnion.2 ⟨j, mem_univ _, mem_union_left _ (by rwa [if_pos x])⟩ : s ∈ seen ask j' ω)
      exact ((k j' (by rw [tab_mono (Nat.succ_le_succ x) (tab_new b')]; nofun)).elim (fun u => (h j').1 (m _ u)) fun u => (h j').2 (m _ u)).elim
  have win : ∀ {p y q} o, Core.tab ask ω T p = some y → o ∈ [8, 48, 52, 64, 80, 84, 96] → (q.drop o).take 32 = lab y ∨ (q.drop o).take 32 = lnk y →
      ∀ n, Core.tab ask ω (n + 1) q ≠ none → Core.tab ask ω n p ≠ none := fun {p y q} o a m e => key a fun j _ => by
    have : (q.drop o).take 32 ∈ flds (Core.tab ask ω j) q := mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem m))
    rcases e with e | e <;> rw [← e]
    exacts [.inl this, .inr this]
  refine ⟨fun a b n c => a n (by rw [tab_ne n.le_succ (b n c)]; exact b n c), win, fun {p y q q0 z} a b c d => key a fun j u => .inr ?_⟩
  have v := (tab_ne j.2.le (win 8 b (by simp) (.inl c) j u)).symm.trans b
  have x : ∃ p y, Core.tab ask ω j p = some y ∧ (q.drop 8).take 32 = lab y := ⟨_, _, v, c⟩
  obtain ⟨y', s, t⟩ := x.choose_spec
  rw [flds, dif_pos x, h.inj j _ _ _ _ s v (t.symm.trans c), d]
  exact mem_insert_self _ _
end ByteValidator.CallFormat
