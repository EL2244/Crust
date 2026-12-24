import MainSet
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset Walk SiblingCounting
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
namespace CodedHypertree
open SkipHypertree (Dg pre)
open scoped Classical

/-! Proposition 8(3): the chance of a lonely node when F is a random function. -/

section counting
variable {A Z Λ : Type} [Fintype A] [Fintype Z] [Fintype Λ]

/-- every label is the label of the same number of outputs -/
def EvenLabel (lab : Z → Λ) : Prop := ∀ y, cnt (fun o => lab o = y) * Fintype.card Λ = Fintype.card Z

lemma cnt_equiv (e : A ≃ Z) (p : Z → Prop) : cnt (fun a => p (e a)) = cnt p :=
  card_equiv e fun a => by simp

/-- a label that keeps a part of the output is even -/
theorem even_part (e : Z ≃ Λ × A) : EvenLabel fun o => (e o).1 := fun y => by
  rw [cnt_equiv e fun o => o.1 = y, Fintype.card_congr e, Fintype.card_prod, mul_comm, cnt_eq,
    show (univ.filter fun o : Λ × A => o.1 = y) = {y} ×ˢ univ by ext ⟨a, b⟩; simp [eq_comm]]
  simp

variable [DecidableEq A]

lemma cnt_update (a : A) (p : (A → Z) → Prop) :
    cnt p * Fintype.card Z = ∑ T : A → Z, cnt fun z => p (Function.update T a z) := by
  have i : Function.Involutive fun s : (A → Z) × Z => (Function.update s.1 a s.2, s.1 a) := fun s => by simp
  rw [← cnt_prod fun s : (A → Z) × Z => p (Function.update s.1 a s.2)]
  refine Eq.trans ?_ (cnt_equiv i.toPerm fun s => p s.1).symm
  rw [cnt_eq, cnt_eq, show (univ.filter fun s : (A → Z) × Z => p s.1) = univ.filter p ×ˢ univ by ext; simp]
  simp

lemma pr_update [Nonempty Z] (a : A) (p : (A → Z) → Prop) (c : ℝ)
    (h : ∀ T, pr (fun z => p (Function.update T a z)) ≤ c) : pr p ≤ c := by
  have z : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have e : (cnt p : ℝ) * Fintype.card Z = ∑ T : A → Z, (cnt fun z => p (Function.update T a z) : ℝ) := by
    exact_mod_cast cnt_update a p
  have := sum_le_card_nsmul univ _ _ fun T _ => (div_le_iff₀ z).1 (h T)
  rw [← e, nsmul_eq_mul, card_univ, ← mul_assoc] at this
  rw [pr, div_le_iff₀' (by exact_mod_cast Fintype.card_pos)]
  exact le_of_mul_le_mul_right this z

lemma EvenLabel.eval [Nonempty Z] {lab : Z → Λ} (h : EvenLabel lab) (a : A) :
    EvenLabel fun T : A → Z => lab (T a) := fun y => by
  have := cnt_update a fun T : A → Z => lab (T a) = y
  simp only [Function.update_self, sum_const, card_univ, smul_eq_mul] at this
  refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Z)) ?_
  rw [mul_right_comm, this, mul_assoc, h y]

/-- no other point has the label of the point a -/
lemma pr_alone [Nonempty Z] {lab : Z → Λ} (h : EvenLabel lab) (a : A) :
    pr (fun g : A → Z => ∀ s, s ≠ a → lab (g s) ≠ lab (g a))
      = (1 - 1 / (Fintype.card Λ : ℝ)) ^ (Fintype.card A - 1) := by
  have z : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty Λ := ⟨lab (Classical.arbitrary Z)⟩
  have l : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have m : ∀ y, ((univ.filter fun o => lab o ≠ y).card : ℝ) = Fintype.card Z * (1 - 1 / Fintype.card Λ) := fun y => by
    have a : (cnt fun o => lab o = y : ℝ) * Fintype.card Λ = Fintype.card Z := by exact_mod_cast h y
    have b : ((univ.filter fun o => lab o = y).card : ℝ) + (univ.filter fun o => lab o ≠ y).card = Fintype.card Z := by
      exact_mod_cast card_filter_add_card_filter_not (s := univ) fun o => lab o = y
    rw [cnt_eq] at a
    field_simp
    nlinarith
  have f : ∀ o, ((univ.filter fun g : A → Z => (∀ s, s ≠ a → lab (g s) ≠ lab (g a)) ∧ g a = o).card : ℝ)
      = (Fintype.card Z * (1 - 1 / Fintype.card Λ)) ^ (Fintype.card A - 1) := fun o => by
    rw [show (univ.filter fun g : A → Z => (∀ s, s ≠ a → lab (g s) ≠ lab (g a)) ∧ g a = o)
        = Fintype.piFinset fun s => if s = a then {o} else univ.filter fun o' => lab o' ≠ lab o from ?_,
      Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ a), if_pos rfl, card_singleton, one_mul,
      prod_congr rfl fun s hs => by rw [if_neg (ne_of_mem_erase hs)], prod_const, card_erase_of_mem (mem_univ a),
      Nat.cast_pow, m, card_univ]
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun ⟨b, c⟩ s => ?_, fun b => ?_⟩
    · split_ifs with e
      · rw [e, c]; exact mem_singleton_self o
      · exact mem_filter.2 ⟨mem_univ _, c ▸ b s e⟩
    · have c : g a = o := by simpa using b a
      exact ⟨fun s e => by simpa [e, c] using b s, c⟩
  haveI : Nonempty A := ⟨a⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A))
  rw [pr, cnt_eq, card_eq_sum_card_fiberwise (f := fun g => g a) (t := univ) (by simp), Nat.cast_sum]
  simp only [filter_filter, f, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, hk, Nat.succ_sub_one,
    mul_pow, pow_succ]
  push_cast
  field_simp

lemma pr_exists [Nonempty Z] (p : A → Z → Prop) (c : ℝ) (h : ∀ a, pr (p a) ≤ c) :
    pr (fun z => ∃ a, p a z) ≤ Fintype.card A * c := by
  have z : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have : cnt (fun z => ∃ a, p a z) ≤ ∑ a, cnt (p a) := by
    rw [cnt_eq, show (univ.filter fun z => ∃ a, p a z) = univ.biUnion fun a => univ.filter (p a) by ext; simp]
    exact card_biUnion_le
  rw [pr, div_le_iff₀ z, mul_assoc, ← card_univ, ← nsmul_eq_mul]
  exact le_trans (by exact_mod_cast this) (sum_le_card_nsmul univ _ _ fun a _ => (div_le_iff₀ z).1 (h a))
end counting

variable {n : ℕ} {K L X O : Type} [Field K]

/-- the block of a secret node depends on the hash only at other nodes -/
lemma hB_other (P : Par n K L X O) (x : Nd n → X) (H) (v) (hv : Secret P v) (e : ∀ w, w ≠ v → H w = P.H w) :
    hB { P with H := H } x v = hB P x v := by
  cases v with
  | sel => exact hv.elim
  | lad k l j i =>
    have pl : ∀ m j', j ≤ j' → pol { P with H := H } x k l m j' = pol P x k l m j' := fun m => by
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro j' h
        have := fun i' => e (.lad k l (j' + 1) i') fun c => by injection c; omega
        simp only [pol, ih (j' + 1) (by omega), this]
    simp only [hB, pl _ j le_rfl]
  | bot l a =>
    have bl : ∀ m (b : Addr Dg n), a.1 ≤ b.1 →
        blk (fun a y B => P.lab (H (.bot l a) y B)) (fun a => x (.bot l a)) P.z 0 P.w m b
          = blk (fun a y B => P.lab (P.H (.bot l a) y B)) (fun a => x (.bot l a)) P.z 0 P.w m b := fun m => by
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro b h
        funext d
        have := e (.bot l (child 0 P.w b d)) fun c => by
          injection c with _ c
          have : b.1 + 1 = a.1 := congrArg Prod.fst c
          omega
        simp only [blk, this, ih (child 0 P.w b d) (Nat.le_succ_of_le h)]
    exact bl _ a le_rfl

namespace Scheme
variable {Rnd Msg Pid : Type} {C U : ℕ} [NeZero C] (S : Scheme n K L X O Rnd Msg C U) (pid : Fin U → Pid)
  (ω : Fin U × {v // Secret S.P v} → X)

/-- the values of F at the secret nodes, for each identifier -/
abbrev Values (Pid : Type) := Pid × {v // Secret S.P v} → X → (Dg → L → K) → O
/-- the scheme with the values T at the secret nodes, where key u has the identifier pid u -/
noncomputable def withValues (T : S.Values Pid) : Scheme n K L X O Rnd Msg C U :=
  { S with F := fun u v => if h : Secret S.P v then T (pid u, ⟨v, h⟩) else S.F u v }

lemma lonely_update (T : S.Values Pid) (u) (v : {v // Secret S.P v}) (g)
    (h : (S.withValues pid (Function.update T (pid u, v) g)).Lonely ω u v) (s) (hs : s ≠ ω (u, v)) :
    S.P.lab (g s ((S.withValues pid T).blk ω u v)) ≠ S.P.lab (g (ω (u, v)) ((S.withValues pid T).blk ω u v)) := by
  have ns : ∀ k l, v.1 = .sel k l → off S.P k ≤ l.length := fun k l e => (e ▸ v.2 : Secret S.P (.sel k l)).elim
  have b : (S.withValues pid (Function.update T (pid u, v) g)).blk ω u v = (S.withValues pid T).blk ω u v := by
    refine (blk_base (S.withValues pid (Function.update T (pid u, v) g)) ω u _ ns).trans (Eq.trans ?_ (blk_base (S.withValues pid T) ω u _ ns).symm)
    refine hB_other ((S.withValues pid T).par u) _ ((S.withValues pid (Function.update T (pid u, v) g)).F u) v v.2 fun w hw => ?_
    simp only [withValues, par]
    split_ifs with c
    · exact Function.update_of_ne (fun e => hw (congrArg (·.2.1) e)) _ _
    · rfl
  have f : (S.withValues pid (Function.update T (pid u, v) g)).F u v = g := by
    simp only [withValues, dif_pos v.2, Function.update_self]
  have k := (S.withValues pid (Function.update T (pid u, v) g)).key_secret ω u v
  have o : (S.withValues pid (Function.update T (pid u, v) g)).val ω u v = g (ω (u, v)) ((S.withValues pid T).blk ω u v) := by
    exact (congrFun (congrFun f _) _).trans (congrArg₂ g k b)
  unfold Lonely at h
  rw [o, b, f] at h
  exact fun e => hs (h.unique e rfl)

variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype X] [Fintype O] [Nonempty O] [Fintype Pid]

/-- F is uniform at the secret nodes and arbitrary elsewhere, identifiers and secrets are arbitrary, and f lists the secret nodes
that a verifier can read. -/
theorem lonely_random (ev : EvenLabel S.P.lab) {ι : Type} [Fintype ι] (f : ι → Nd n)
    (hf : ∀ R ρ, S.Masked R.I → Used S.P ρ → Secret S.P (nd S.P R ρ) → ∃ i, f i = nd S.P R ρ) :
    pr (fun T : S.Values Pid => (S.withValues pid T).HasLonely ω)
      ≤ U * Fintype.card ι * (1 - 1 / (Fintype.card (L → K) : ℝ)) ^ (Fintype.card X - 1) := by
  have := pr_exists (fun (p : Fin U × ι) (T : S.Values Pid) => Secret S.P (f p.2) ∧ (S.withValues pid T).Lonely ω p.1 (f p.2))
    ((1 - 1 / (Fintype.card (L → K) : ℝ)) ^ (Fintype.card X - 1)) fun ⟨u, i⟩ => by
      by_cases c : Secret S.P (f i)
      · refine pr_update (pid u, ⟨f i, c⟩) _ _ fun T => ?_
        rw [← pr_alone (ev.eval ((S.withValues pid T).blk ω u (f i))) (ω (u, ⟨f i, c⟩))]
        exact div_le_div_of_nonneg_right (Nat.cast_le.2 (cnt_mono fun g h =>
          S.lonely_update pid ω T u ⟨f i, c⟩ g h.2)) (by positivity)
      · have l : (1 : ℝ) ≤ Fintype.card (L → K) := by exact_mod_cast Fintype.card_pos
        simp only [c, false_and, pr, cnt, filter_false, card_empty, Nat.cast_zero, zero_div]
        exact pow_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 l)) _
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at this
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (cnt_mono ?_)) (by positivity)) this
  rintro T ⟨u, R, ρ, a, b, c, d⟩
  obtain ⟨i, e⟩ := hf R ρ a b c
  exact ⟨(u, i), e ▸ c, e ▸ d⟩
end Scheme

/-! The main set. -/

variable {E : Type} (pts : Fin 20 ↪ K) (H : Nd 75 → X → (Dg → Fin 2 → K) → Bits × E)
  (lab : Bits × E → Fin 2 → K) (c0 : Fin 2 → K) (z : Dg → Fin 2 → K)
local notation "P₀" => mainSet pts H lab c0 z

/-- an index, with a node of one of the ladders on it or of its bottom walk -/
abbrev Name := Index × ((Fin 11 × Σ j : Fin 13, Fin (if j.1 ≤ 1 then 1 else if j.1 = 2 then 2 else 4) × Dg) ⊕
  Σ t : Fin 75, Fin (min (t + 1) 4) → Dg)
def Name.node : Name → Nd 75
  | (I, .inl (k, ⟨j, p, s⟩)) => .lad k (pre I.digits (5 + 3 * k)) (j + 1) (p, s)
  | (I, .inr ⟨t, g⟩) => .bot (pre I.digits 35)
      (t + 1, fun p => if h : p.1 ≤ t ∧ t - 3 ≤ p.1 then some (g ⟨t - p, by omega⟩) else none)

lemma card_name : Fintype.card Name = 2 ^ 60 * 20452 := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, card_index]
  decide +kernel

lemma name_onto (R : Rt 75) (ρ) (hm : ∀ k < (P₀).D, ∀ r < (P₀).s k, (P₀).ok (off P₀ k + r) (R.I (off P₀ k + r)))
    (us : Used P₀ ρ) (se : Secret P₀ (nd P₀ R ρ)) : ∃ i : Name, i.node = nd P₀ R ρ := by
  have o : ∀ k < 11, off P₀ (k + 1) = 5 + 3 * k := by simp only [off, mainSet]; decide
  have sp : ∀ m : Fin 35, ∃ k < 11, ∃ r < (P₀).s k, off P₀ k + r = m := by simp only [off, mainSet]; decide
  let I : Index := ⟨fun m => R.I m, fun m => by
    obtain ⟨k, a, r, b, e⟩ := sp m
    have := hm k a r b
    rwa [e] at this⟩
  have pI : ∀ m ≤ 35, pre I.digits m = pre R.I m := fun m h =>
    List.map_congr_left fun p hp => dif_pos ((List.mem_range.1 hp).trans_le h)
  cases ρ with
  | l k j t =>
    obtain ⟨a, _, b, c, d⟩ := se
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    refine ⟨(I, .inl (⟨k, a⟩, ⟨⟨j, c⟩, ⟨_, d⟩, (R.e k (j + 1) t).2⟩)), ?_⟩
    have a' : k < 11 := a
    simp only [Name.node, nd, o k a, pI _ (show 5 + 3 * k ≤ 35 by omega)]
  | a k r =>
    simp only [nd] at se ⊢
    split_ifs at se ⊢ with h1 h2
    · exact se.elim
    · exact (se.2.2.1.ne rfl).elim
    · obtain rfl : k = 11 := le_antisymm us.1 (not_lt.1 h1)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 from se.2.1.ne')
      have ht : t < 75 := se.2.2
      refine ⟨(I, .inr ⟨⟨t, ht⟩, fun i => R.y ⟨t - i, by omega⟩⟩), ?_⟩
      simp only [Name.node, o 10 (by decide), pI _ le_rfl, addr]
      congr 2
      funext p
      show _ = if p.1 < t + 1 ∧ (p.1 < 0 ∨ t + 1 - 4 ≤ p.1) then _ else _
      split_ifs with a b
      · exact congrArg (fun i => some (R.y i)) (Fin.ext (by simp only []; omega))
      · omega
      · omega
      · rfl

lemma card_label [Fintype K] (hK : Nat.card K = 2 ^ 64) : Fintype.card (Fin 2 → K) = 2 ^ 128 := by
  rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := K), hK]; rfl

set_option exponentiation.threshold 300 in
lemma numbers (u : ℝ) (m : ℕ) (hu : u ≤ 2 ^ 30) (hm : m + 1 = 2 ^ 136) :
    u * (2 ^ 60 * 20452 : ℕ) * (1 - 1 / ((2 ^ 128 : ℕ) : ℝ)) ^ m ≤ 1 / 2 ^ 265 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have e0 := Real.one_sub_le_exp_neg (1 / 2 ^ 128)
  have e1 := pow_le_pow_left₀ (by norm_num) e0 m
  have e2 : Real.exp (-(1 / 2 ^ 128)) ^ m * (Real.exp (-(1 / 2 ^ 128)) * Real.exp 1 ^ 256) = 1 := by
    rw [← mul_assoc, ← pow_succ, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff, hm]
    norm_num
  have e3 := mul_le_mul e0 (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 256) (by positivity) (by positivity)
  have e4 : (2 : ℝ) ^ 30 * (2 ^ 60 * 20452 : ℕ) * 2 ^ 265 ≤ (1 - 1 / 2 ^ 128) * 2.7182818283 ^ 256 := by norm_num
  have e5 := (mul_le_mul_of_nonneg_left (e4.trans e3) (pow_nonneg (Real.exp_pos _).le m)).trans_eq e2
  have e6 : (0 : ℝ) ≤ (1 - 1 / 2 ^ 128) ^ m := pow_nonneg (by norm_num) m
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ 2 ^ 30 * (2 ^ 60 * 20452 : ℕ) * Real.exp (-(1 / 2 ^ 128)) ^ m * 2 ^ 265 := by gcongr
    _ = _ := by ring
    _ ≤ 1 := e5

/-- at the main set over a field with 2^64 elements, with secrets of 136 bits and up to 2^30 keys: at most 2^-265 -/
theorem main_lonely {Rnd Msg Pid : Type} {C U : ℕ} [NeZero C] [Fintype K] [Fintype X] [Fintype E] [Fintype Pid]
    (S : Scheme 75 K (Fin 2) X (Bits × E) Rnd Msg C U) (hP : S.P = P₀) (ev : EvenLabel lab)
    (hK : Nat.card K = 2 ^ 64) (hX : Fintype.card X = 2 ^ 136) (hU : U ≤ 2 ^ 30) (pid : Fin U → Pid)
    (ω : Fin U × {v // Secret S.P v} → X) :
    pr (fun T : S.Values Pid => (S.withValues pid T).HasLonely ω) ≤ 1 / 2 ^ 265 := by
  haveI : Nonempty (Bits × E) := ⟨H (.sel 0 []) (S.ctr 0) z⟩
  refine (S.lonely_random pid ω (by rw [hP]; exact ev) Name.node fun R ρ a b c => ?_).trans ?_
  · unfold Scheme.Masked at a
    rw [hP] at a b c ⊢
    exact name_onto pts H lab c0 z R ρ a b c
  rw [card_name, hX, card_label hK]
  exact numbers _ _ (by exact_mod_cast hU) (by decide +kernel)

/-- over a field with 2^64 elements, outputs of 256 bits have such a label -/
theorem main_even [Fintype K] [Fintype E] (hK : Nat.card K = 2 ^ 64) (hE : Fintype.card E = 2 ^ 76) :
    Fintype.card (Bits × E) = 2 ^ 256 ∧ ∃ lab : Bits × E → Fin 2 → K, EvenLabel lab := by
  have a : Fintype.card (Bits × E) = 2 ^ 256 := by
    rw [Fintype.card_prod, LadderHypertree.card_dig, hE]; decide +kernel
  refine ⟨a, _, even_part (A := Fin 2 → K) (Fintype.equivOfCardEq ?_)⟩
  rw [a, Fintype.card_prod, card_label hK]; decide +kernel

/-- whatever the length of the secrets, some values of F make a node lonely -/
theorem main_some_lonely {Rnd Msg : Type} {C U : ℕ} [NeZero C] (S : Scheme 75 K (Fin 2) X (Bits × E) Rnd Msg C U)
    (hP : S.P = P₀) (u : Fin U) (o o') (h : lab o' ≠ lab o) (ω : Fin U × {v // Secret S.P v} → X) :
    ∃ T, (S.withValues id T).HasLonely ω := by
  let R : Rt 75 := ⟨fun _ => 0, fun _ => 0, fun _ _ _ => (0, 0)⟩
  have se : Secret S.P (nd S.P R (.a 11 1)) := by
    rw [hP]; exact ⟨Scheme.pre_length _ _, Nat.one_pos, (by decide : 1 ≤ 75)⟩
  let T : S.Values (Fin U) := fun p x _ => if x = ω p then o else o'
  have f : (S.withValues id T).F u (nd S.P R (.a 11 1)) = T (u, ⟨_, se⟩) := dif_pos se
  have k := (S.withValues id T).key_secret ω u ⟨_, se⟩
  have e : (S.withValues id T).val ω u (nd S.P R (.a 11 1)) = o := (congrFun (congrFun f _) _).trans (if_pos k)
  refine ⟨T, u, R, .a 11 1, fun _ _ _ _ => ?_, ?_, se, _, rfl, fun s hs => ?_⟩
  · show S.P.ok _ _ = true
    rw [hP]; simp [mainSet, mask, R]
  · show Used S.P _
    rw [hP]; exact ⟨le_rfl, by simp [len, mainSet]⟩
  · by_contra c
    have a : S.P.lab o' = S.P.lab o := (congrArg S.P.lab ((congrFun (congrFun f _) _).trans
      (if_neg fun b => c (b.trans k.symm)))).symm.trans (hs.trans (congrArg S.P.lab e))
    rw [hP] at a
    exact h a

#print axioms even_part
#print axioms Scheme.lonely_random
#print axioms main_lonely
#print axioms main_even
#print axioms main_some_lonely
end CodedHypertree
