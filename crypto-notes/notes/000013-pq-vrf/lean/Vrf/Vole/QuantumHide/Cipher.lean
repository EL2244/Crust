import Vrf.Vole.Proof.Quantum.CipherMain
import Vrf.Vole.Proof.Quantum.CipherSizes
import Vrf.Vole.Sound.Witness.Real
import Vrf.Vole.Witness.Heap
import Vrf.Qrom.Witness.Trees
/-! # Trees from an ideal cipher: the claims hold, instances at full size, pins, and what breaks the planting -/
noncomputable section
namespace Vrf.Vole
theorem cipherHides : CipherHides := Ciphered.hashed_hides
theorem sentHides : SentHides := Ciphered.sent_hides
theorem cipherSizes : CipherSizes := Ciphered.sizes
namespace CipherWitness
open Classical Common Gadget Shape Fintype Nizk Qrom Vrf.Math Real
open Vrf.Qrom.Normal.Trees.Witness (finite_pt)
open Vrf.Ring.Code (Leaf heap formed)
open Witness (G₁ exact₁ valid₁ sizes₁)
open scoped ENNReal
theorem above_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.above hid + 1 ≤ t.count hid + t.leaves.countP (hid ·) := by
  induction t with
  | leaf x => by_cases h : hid x <;> simp [Tr.above, Tr.count, Tr.leaves, h]
  | node p l r hl hr => rw [Tr.above, Tr.count]; split <;> simp only [Tr.leaves, List.countP_append] <;> omega
theorem exists_even {B T : Type} [Fintype B] [Fintype T] [Nonempty B] [Nonempty T] {k} (h : card B = card T * (k + 1)) :
    ∃ f : B → T, (unif B).map f = unif T := by
  let e : B ≃ T × Fin (k + 1) := equivOfCardEq (by simpa using h)
  exact ⟨fun b => (e b).1, ext_mean fun φ => by rw [mean_map, mean_unif_congr e fun x => φ x.1, mean_unif_prod]; simp only [mean_const]⟩
/-- The same tree with its nodes renamed. -/
def rename {P P' ι : Type} (f : P → P') : Tr P ι → Tr P' ι | .leaf x => .leaf x | .node p l r => .node (f p) (rename f l) (rename f r)
theorem rename_same {P P' ι : Type} (f : P → P') (t : Tr P ι) : (rename f t).leaves = t.leaves ∧ (rename f t).nodes = t.nodes.map f ∧
    ∀ hid, (rename f t).count hid = t.count hid := by
  induction t with
  | leaf => exact ⟨rfl, rfl, fun _ => rfl⟩
  | node p l r hl hr => simp [rename, Tr.leaves, Tr.nodes, Tr.count, hl, hr]
theorem node_lt {p q : ℕ} (h : q ∈ (heap p).nodes) : q < 22528 := by
  fun_induction heap p with
  | case1 p c a b =>
    simp only [Tr.nodes, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    exacts [c.2, a h, b h]
  | case2 => cases h
abbrev Node := Fin 22528
/-- The heap of ref.py. -/
def tree : Tr Node Leaf × Tr Node Leaf := (rename (Fin.ofNat _) (heap 2), rename (Fin.ofNat _) (heap 3))
theorem tree_formed : Tr.Formed tree := by
  simp only [Tr.Formed, tree, rename_same, ← List.map_append]
  refine ⟨formed.1, formed.2.1, formed.2.2.map_on fun x hx y hy e => ?_⟩
  have := (List.mem_append.1 hx).elim node_lt node_lt; have := (List.mem_append.1 hy).elim node_lt node_lt
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this; omega
theorem card_leaf : card Leaf = 22528 := by simp [ZMod.card]
/-- The form before salts and coins are chosen: 840 bits at degree 9. -/
@[reducible] def start : Whole := { Real.whole with G := G₁, R := rel (.inr 0), P := Node, tree, formed := tree_formed, cap := 106 }
variable (A B Sent D : Type) [Fintype A] [Fintype B] [Fintype Sent] [Fintype D] [Nonempty A] [Nonempty B] [Nonempty Sent] [Nonempty D]
abbrev All := Script (S := start.S) start.R (Gf 128 × Sent)
instance : Fintype start.S.First := haveI : Fintype start.S.Fix := inferInstance; inferInstance
instance : Fintype (All Sent) :=
  haveI : Fintype (Option ((Fin 4 → G₁.K) × (Fin 4 → G₁.K) × Unit)) := inferInstance
  haveI : Fintype (Option ((Fin 8 → G₁.K) × G₁.K)) := inferInstance
  inferInstanceAs (Fintype ((Gf 128 × (Gf 128 × Sent) × start.S.First × Unit) × Option ((Fin 4 → G₁.K) × (Fin 4 → G₁.K) × Unit) ×
    (Fin 1 → Option Unit) × Option ((Fin 8 → G₁.K) × G₁.K)))
instance : Nonempty (All Sent) := ⟨(((0 : Gf 128), (0, Classical.arbitrary _), (0, 0, 0), ()), none, fun _ => none, none)⟩
/-- One heap for 11 groups of 2^11 leaves, nine further bits, and openings of at most 106 seeds. -/
@[reducible] def base (co : Coins Long Sent) : Whole :=
  { start with z := ⟨Gf 128 × Sent, Sent, D, Long, 2 ^ 32, 1, 2 ^ 9, true, true⟩, co := co, sa := .direct (.refl _) }
theorem tapes (i : Fin 11) : ∃ f : (Fin 10 → Bits (Fin 128)) → start.S.Tape i, (unif _).map f = unif _ :=
  exists_even (k := 2 ^ 52 - 1) (by
    have : start.S.n i + 1 = 11 := rfl
    simp only [card_prod, card_fun, card_sum, ZMod.card, card_fin, this, card_empty, ← pow_mul, ← pow_add]
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add])
variable (hB : card B ≤ 2 ^ 108)
/-- Ten blocks a leaf, and each node and leaf is its own counter. -/
def grown (co : Coins Long Sent) (sent : Option (Sent ≃ A × B)) : CipherTree :=
  { base Sent D co with
    A := A, B := B, Ctr := Node × Bool ⊕ Leaf × Fin 10, nb := 10, h := 2 ^ 10, ctr := .refl _
    blk := (Function.Embedding.nonempty_of_card_le (by
      simp only [card_prod, card_sum, card_leaf, card_bool, card_fin, card_bits]; omega)).some
    cut := fun i => (tapes i).choose, even := fun i => by convert (tapes i).choose_spec
    name := .refl _, direct := rfl, sent := sent
    few := fun c hc => by
      have a := above_le (Whole.hid (F := base Sent D co) c) (base Sent D co).tree.1
      have b := above_le (Whole.hid (F := base Sent D co) c) (base Sent D co).tree.2
      have n : ((base Sent D co).tree.1.leaves ++ (base Sent D co).tree.2.leaves).countP (Whole.hid (F := base Sent D co) c ·) ≤ 11 := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((base Sent D co).formed.1.filter _)]
        refine (Finset.card_le_card_of_injOn (t := Finset.univ) (·.1) (by simp) fun x hx y hy e => ?_).trans_eq (card_fin 11)
        simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq, Whole.hid] at hx hy
        obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
        obtain rfl : i = j := e
        rw [show a = b from (@of_decide_eq_true _ (_) hx.2).trans (@of_decide_eq_true _ (_) hy.2).symm]
      rw [List.countP_append] at n
      change _ + _ ≤ 106 at hc
      change _ + 10 * 11 ≤ _
      omega }
/-- With a running transcript. -/
def ciphered (co : Coins Long Sent) (sent : Option (Sent ≃ A × B)) : Ciphered := { grown A B Sent (All Sent) hB co sent with script := .refl _ }
theorem premises (co : Coins Long Sent) (h : co.Underived) (sent) : let F := grown A B Sent D hB co sent
    F.Fine ∧ F.blocks = 270336 ∧ card F.Seed = 2 ^ 128 ∧ F.h = 2 ^ 10 ∧ 2 ≤ F.nb ∧ 2 ^ 256 ≤ card F.Com :=
  ⟨⟨exact₁.1, graded _, @finite_pt _ _ _ (inferInstanceAs (Finite (Gf 128))) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Node)) (inferInstanceAs (Finite (Option _))), h, rfl⟩,
    (congrArg (12 * ·) ((grown A B Sent D hB co sent).card_leaf.symm.trans ((@card_congr _ Leaf (_) _ (.refl _)).trans card_leaf)) :), card_bits _, rfl, (by decide : 2 ≤ 10), (card_bits _).ge⟩
theorem rate : (1 - valid G₁ sizes₁ (Fits G₁ tree 106)) ^ 2 ^ 32 ≤ 1 / 2 ^ 173 := by
  have e : Fits G₁ (heap 2, heap 3) 106 = Fits G₁ tree 106 := by funext c; simp only [Fits, tree, (rename_same ..).2.2]
  have p := sub_nonneg.1 (invalid_nonneg (X := wholeSpace G₁ (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4 sizes₁ ℕ) (Fits G₁ tree 106))
  exact pow_le_of_rate (s := 173) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (valid₁.trans_eq (congrArg _ e)) (by positivity))) p
/-- No counter serves with chance 2^-173 at most. -/
theorem stuck_le (co : Coins Long Sent) (sent) : (ciphered A B Sent hB co sent).faker.stuck ≤ 1 / 2 ^ 173 :=
  have e (F : Ciphered) : F.faker.stuck = (1 - valid F.G F.z (Fits F.G F.tree F.cap)) ^ F.z.counters := hashedStuck ..
  (e _).trans_le rate
def wide : Ciphered := ciphered (Bits (Fin 128)) (Bits (Fin 96)) Unit ((card_bits _).trans_le (by norm_num)) (.keyed () 0) none
def narrow : Ciphered := ciphered Unit (Bits (Fin 108)) (Unit × Bits (Fin 108)) (card_bits _).le .fresh (some (.refl _))
/-- CipherHides at a salt of 128 + 96 bits and μ = 2: all premises hold, and the load is 5/2^128. -/
theorem wide_hides : wide.Hides false 1 2 (fun q d h n => Core.work q d (h + n + 1) ^ 3 / (2 ^ 224) ^ 2) ∧ wide.load 2 ≤ 5 / 2 ^ 128 ∧
    wide.clash 2 ≤ 1 / 2 ^ 106 ∧ wide.classes ≤ 1 / 2 ^ 118 ∧ wide.faker.stuck ≤ 1 / 2 ^ 173 := by
  obtain ⟨a, b, c, d, e, f⟩ : wide.Fine ∧ wide.blocks = 270336 ∧ card wide.Seed = 2 ^ 128 ∧ wide.h = 2 ^ 10 ∧ 2 ≤ wide.nb ∧
    2 ^ 256 ≤ card wide.Com := premises _ _ _ _ ((card_bits 96).trans_le (by norm_num)) (.keyed () 0) trivial _
  have s : card (wide.A × wide.B) = 2 ^ 224 := by
    rw [card_prod, show card wide.A = _ from card_bits 128, show card wide.B = _ from card_bits 96, ← pow_add]
  obtain ⟨l, k, m, -⟩ := cipherSizes wide.toCipherTree 2 c d.le (by norm_num) ((card_bits 96).trans_le (by norm_num))
  have := cipherHides wide 2 a (by rw [b, c]; norm_num) rfl rfl
  rw [s, Nat.cast_pow, Nat.cast_ofNat] at this
  refine ⟨this, l.trans_eq (by norm_num), k.trans (by rw [b]; norm_num), m s.le (by rw [b]; norm_num) e f, stuck_le ..⟩
/-- A 128-bit key, a sent salt of 108 bits and μ = 3: all premises hold, and the load is 7/2^128. -/
theorem narrow_hides (j) : narrow.Hides true j 3 (fun _ _ _ n => n.choose 4 / (2 ^ 108) ^ 3) ∧ narrow.load 3 ≤ 7 / 2 ^ 128 ∧ card narrow.A = 1 ∧
    narrow.clash 3 ≤ 1 / 2 ^ 106 ∧ narrow.classes ≤ 1 / 2 ^ 118 ∧ narrow.faker.stuck ≤ 1 / 2 ^ 173 := by
  obtain ⟨a, b, c, d, e, f⟩ : narrow.Fine ∧ narrow.blocks = 270336 ∧ card narrow.Seed = 2 ^ 128 ∧ narrow.h = 2 ^ 10 ∧ 2 ≤ narrow.nb ∧
    2 ^ 256 ≤ card narrow.Com := premises _ _ _ _ (card_bits 108).le .fresh trivial _
  have s : card (narrow.A × narrow.B) = 2 ^ 108 := by
    rw [card_prod, show card narrow.A = _ from card_unit, show card narrow.B = _ from card_bits 108, one_mul]
  obtain ⟨l, k, m, -⟩ := cipherSizes narrow.toCipherTree 3 c d.le (by norm_num) (card_bits 108).le
  have := sentHides narrow j 3 a (by rw [b, c]; norm_num) rfl rfl
  rw [s, Nat.cast_pow, Nat.cast_ofNat] at this
  exact ⟨this, l.trans_eq (by norm_num), card_unit, k.trans (by rw [b]; norm_num), m (s.trans_le (by norm_num)) (by rw [b]; norm_num) e f, stuck_le ..⟩
/-- The terms of the bound but the first and the last, at the work 2^120 and 2^64 proofs. -/
theorem bound_le {F : Ciphered} {μ n : ℕ} {W crowd l : ℝ} (hμ : μ = 2 ∨ μ = 3) (w : 0 ≤ W) (hW : W ≤ 2 ^ 120) (hn : n ≤ 2 ^ 64) (hS : card F.Seed = 2 ^ 128)
    (hh : F.h = 2 ^ 10) (hl : F.load μ ≤ l ^ 2 / 2 ^ 120) (l0 : 0 ≤ l) (hk : F.co.load ≤ 1 / 2 ^ 256) (hc : F.clash μ ≤ 1 / 2 ^ 106)
    (hm : F.classes ≤ 1 / 2 ^ 118) (hs : F.faker.stuck ≤ 1 / 2 ^ 173) : F.bound μ n W crowd ≤ l + 1 / 2 ^ 33 + crowd := by
  have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2 / 2 ^ 120) : √(W * x) ≤ y := Real.sqrt_le_iff.2 ⟨y0, by
    calc _ ≤ W * (y ^ 2 / 2 ^ 120) := by gcongr
      _ ≤ 2 ^ 120 * (y ^ 2 / 2 ^ 120) := by gcongr
      _ = _ := by field_simp⟩
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have a := root l0 hl
  have b := root (x := 16 / (card F.Seed : ℝ) ^ 2) (y := 1 / 2 ^ 66) (by positivity) (by rw [hS]; norm_num)
  have c := root (y := 1 / 2 ^ 68) (by positivity) (hk.trans (by norm_num))
  have d : n * (F.clash μ + 2 * F.faker.stuck) ≤ 2 ^ 64 * (1 / 2 ^ 106 + 2 * (1 / 2 ^ 173)) :=
    (mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg).trans (mul_le_mul_of_nonneg_right n' (by positivity))
  have e : ((F.h * n).choose (μ + 1) : ℝ) / card F.Seed ^ μ ≤ 1 / 2 ^ 34 := by
    have : ((F.h * n).choose (μ + 1) : ℝ) ≤ (2 ^ 74) ^ (μ + 1) := by
      exact_mod_cast (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (show F.h * n ≤ 2 ^ 74 by rw [hh]; omega) _)
    rw [hS]
    refine (div_le_div_of_nonneg_right this (by positivity)).trans ?_
    rcases hμ with rfl | rfl <;> norm_num
  rw [Ciphered.bound]; norm_num at b c d e hm ⊢; linarith
theorem work_more {q d h n : ℕ} (hW : Core.work q d h ≤ 2 ^ 120) (hn : n ≤ 2 ^ 64) : Core.work q d (h + n + 1) ≤ 2 ^ 121 := by
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have a : √h + 2 * √(q * d) ≤ 2 ^ 60 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (hW.trans_eq (by norm_num))
  have b : √(h + n + 1 : ℝ) ≤ √h + 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt (h.cast_nonneg (α := ℝ)), Real.sqrt_nonneg (h : ℝ)]⟩
  exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) ^ 60 + 2 ^ 33 by linarith) 2).trans (by norm_num)
/-- At the work 2^120 and 2^64 proofs the bound of wide_hides is below 1/7, and that of narrow_hides below 1/6. -/
theorem figure (q d h n : ℕ) (hn : n ≤ 2 ^ 64) :
    (Core.work q d h ≤ 2 ^ 120 → wide.bound 2 n (Core.work ((1 : ℕ) * q) d h) (Core.work q d (h + n + 1) ^ 3 / (2 ^ 224) ^ 2) ≤ 1 / 7) ∧
    ∀ j : ℕ, Core.work (j * q) d h ≤ 2 ^ 120 → narrow.bound 3 n (Core.work (j * q) d h) (n.choose 4 / (2 ^ 108) ^ 3) ≤ 1 / 6 := by
  refine ⟨fun hW => ?_, fun j hW => ?_⟩
  · obtain ⟨-, l, k, m, s⟩ := wide_hides
    rw [Nat.cast_one, one_mul]
    refine (bound_le (l := 14 / 100) (.inl rfl) (sq_nonneg _) hW hn (card_bits _) rfl (l.trans (by norm_num)) (by norm_num)
      (congrArg (1 / ·) (by exact_mod_cast card_bits 256 : (card Long : ℝ) = 2 ^ 256)).le k m s).trans ?_
    have := pow_le_pow_left₀ (sq_nonneg _) (work_more hW hn) 3
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ (2 ^ 224) ^ 2 by positivity)
    norm_num at this ⊢; linarith
  · obtain ⟨-, l, -, k, m, s⟩ := narrow_hides 0
    refine (bound_le (l := 166 / 1000) (.inr rfl) (sq_nonneg _) hW hn (card_bits _) rfl (l.trans (by norm_num)) (by norm_num)
      (show (0 : ℝ) ≤ _ by positivity) k m s).trans ?_
    have : (n.choose 4 : ℝ) ≤ (2 ^ 64) ^ 4 := by exact_mod_cast (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hn _)
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ (2 ^ 108) ^ 3 by positivity)
    norm_num at this ⊢; linarith
/-- Pin: with a hashed salt a node makes two encryptions under the key seed ‖ A, at the blocks B ‖ counter. -/
theorem node_pin (F : CipherTree) (h : F.sent = none) {G : Type} {RG : G → Type} (t σ p s) : let d : F.A × F.B := t (.inl (.inr (.inl σ)))
    val t (F.route (RG := RG) (.inr (.node σ p s))) = (t (.inl (.inr (.inr ((s, d.1), true, F.blk (d.2, F.ctr (.inl (p, false))))))),
      t (.inl (.inr (.inr ((s, d.1), true, F.blk (d.2, F.ctr (.inl (p, true)))))))) := by
  simp only [CipherTree.route, CipherTree.enc, CipherTree.short, h, Option.elim_none, val_bind, val_pure]; rfl
/-- **Parents first.** If a triple's output is its own seed, the planted cipher is not uniform. -/
theorem order_needed : let φ (E : Plant.Fam Bool Unit) := ind (∀ k, E (k, ()) false ≠ k)
    (mean (unif (Unit → Bool)) fun ω => mean (unif _) fun E => φ (Plant.run ω [⟨(), (), false, ()⟩] [] E)) ≠ mean (unif _) φ := by
  intro φ
  have a (ω E) : φ (Plant.run ω [⟨(), (), false, ()⟩] [] E) = 0 :=
    ind_neg fun h => h (ω ()) (by simpa [Plant.run, Plant.Clash, Plant.Tri.at] using Plant.put_self E ((ω (), ()), false, ω ()))
  simp only [a, mean_const]
  exact fun e => (mean_ind_eq_zero ..).1 e.symm (fun k => if k.1 then 1 else Equiv.swap false true) (by simp) (by decide)
end CipherWitness
end Vrf.Vole
