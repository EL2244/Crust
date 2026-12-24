import Vrf.Vole.Witness.HideFresh
/-! # The premises of Theorem 3 and of its steps, side by side at the page's sizes -/
noncomputable section
namespace Vrf.Vole.Witness.Hide
open Classical Common Gadget Shape Fintype

abbrev said : lean.R.Say := ((), fun _ _ => ())
abbrev fixedMessages := (Outer.fixed (S := lean.S) lean.R said).hiding
theorem nat_bits (k : ℕ) : card (Bits (Fin k)) = 2 ^ k := by simp [ZMod.card]
/-- At nine trees and 112 bits with derived coins, all premises of the claims on the slim proof hold with M = 2^256, and a request is served. -/
theorem lean_met : fixedMessages.Direct (fun _ w => w) (fun _ => said) ∧ fixedMessages.rel () 1 ∧
    lean.G.Exact ∧ lean.R.Graded (lean.dm + 1) ∧ lean.co.Unkeyed ∧ 0 < lean.t ∧
    (Apart lean.sa lean.co (2 ^ card lean.Head) (2 ^ 256) ∧ (2 ^ 256 : ℝ) ≤ card lean.z.D ∧ (2 ^ 256 : ℝ) ≤ card lean.Com ^ lean.G.τ) ∧
    (lean.co = .derived () ∧ lean.t = 1 ∧ lean.sa.Room (2 ^ 256) ∧ card lean.z.D = 2 ^ 256 ∧ 2 ^ 256 ≤ card lean.Com ^ lean.G.τ ∧
      card lean.G.Chal = 2 ^ 112 ∧ lean.z.counters = 2 ^ 32 ∧ lean.z.num = 2 ^ (112 - 64) / 9 ∧ lean.z.den = 2 ^ 64) ∧
    (lean.system fixedMessages).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv lean.S lean.R : ℝ) ^ 2 / 2 ^ 256 := by
  have d := (directCases lean.S lean.R).2 said
  have c : 2 ^ 256 ≤ card lean.Com ^ lean.G.τ := by
    rw [show card lean.Com = 2 ^ 136 from nat_bits 136, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (show 256 ≤ 136 * 9 by omega)
  have b : card lean.G.Chal = 2 ^ 112 := Nat.card_eq_fintype_card.symm.trans (Crt.exact_sets (9, 112) (by decide)).2.2.1
  exact ⟨d, ⟨holds, served.2⟩, Crt.exact_9_112, graded, trivial, one_pos, ⟨(bits 256).ge, (bits 256).ge, le_trans (by norm_num) (congrArg (· ^ 9) (bits 136)).ge⟩,
    ⟨rfl, rfl, (bits 256).ge, nat_bits 256, c, b, rfl, rfl, rfl⟩,
    (leanHidesAt lean _ _ _ _ _ _ () 112 9 d Crt.exact_9_112 graded rfl rfl (bits 256).ge (nat_bits 256) c (by omega) (by omega) (by omega)
      le_rfl b rfl rfl rfl).1⟩
/-- On one tree of 11 groups of 2^11 leaves, the premises hold with M = 2^256, for fresh coins and for derived coins with a
salt of 128 bits, and a request is served in both cases. -/
theorem whole_met : (wholeFresh.G.Exact ∧ wholeFresh.R.Graded (wholeFresh.dm + 1) ∧ wholeFresh.co.Unkeyed ∧ 0 < wholeFresh.t ∧
      Apart wholeFresh.sa wholeFresh.co (min (2 ^ card wholeFresh.Tail) (card wholeFresh.Seed)) (2 ^ 256) ∧
      (2 ^ 256 : ℝ) ≤ card wholeFresh.z.D ∧ (2 ^ 256 : ℝ) ≤ card wholeFresh.Com ^ wholeFresh.G.τ ∧
      (Outer.leak (S := wholeFresh.S) wholeFresh.R).hiding.Direct (fun _ w => w) Prod.snd ∧
      (Outer.leak (S := wholeFresh.S) wholeFresh.R).hiding.rel ((1 : Math.Gf 128), Real.say _) 1) ∧
    wholeShort.G.Exact ∧ wholeShort.R.Graded (wholeShort.dm + 1) ∧ wholeShort.co = .derived () ∧ wholeShort.sa = .hashed ∧
      wholeShort.z.binds ∧ 0 < wholeShort.t ∧ (2 ^ 256 : ℝ) ≤ card wholeShort.z.D ∧ (2 ^ 256 : ℝ) ≤ card wholeShort.Com ^ wholeShort.G.τ ∧
      (Outer.leak (S := wholeShort.S) wholeShort.R).hiding.rel ((1 : Math.Gf 128), Real.say _) 1 := by
  have m : (2 : ℝ) ^ 128 ≤ min ((2 : ℝ) ^ card (Fin 840)) (card (Bits (Fin 128)) : ℝ) :=
    le_min (pow_le_pow_right₀ one_le_two (by simp)) (bits 128).ge
  have c : (2 ^ 256 : ℝ) ≤ card (Bits (Fin 256)) ^ 11 :=
    le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)) (congrArg (· ^ 11) (bits 256)).ge
  exact ⟨⟨Crt.exact_11_121, Real.graded _, trivial, by decide,
    ⟨(bits 256).ge, le_trans (by norm_num) (mul_le_mul (bits 128).ge m (by positivity) (by positivity))⟩, (bits 256).ge, c,
    (directCases ..).1, Real.holds_one _, fun y hy _ e => by
      cases (PMF.mem_support_pure_iff _ _).1 hy; exact one_ne_zero (congrFun e (0 : Fin 840))⟩,
    Crt.exact_11_121, Real.graded _, rfl, rfl, rfl, by decide, (bits 256).ge, c, Real.holds_one _, fun y hy _ e => by
      cases (PMF.mem_support_pure_iff _ _).1 hy; exact one_ne_zero (congrFun e (0 : Fin 840))⟩
/-- With 128 fresh bits first and a constraint on the witness, the premises of zero knowledge hold at nine trees and 112 bits,
the bound on hiding among them. -/
theorem fresh_met : Nonempty (Faker headFresh.ops) ∧ ¬ headFresh.co.once ∧ headOuter.Honest ∧ headOuter.Padded ∧ headOuter.Offset ∧ headOuter.Spread (1 / (2 ^ 128 - 1)) ∧
    headOuter.rel () 1 ∧ card headFresh.Head = 128 ∧ headFresh.co = .fresh ∧ headFresh.G.Exact ∧ headFresh.R.Graded (headFresh.dm + 1) ∧
    0 < headFresh.t ∧ Apart headFresh.sa headFresh.co (2 ^ card headFresh.Head) (2 ^ 256) ∧ (2 ^ 256 : ℝ) ≤ card headFresh.z.D ∧
    (2 ^ 256 : ℝ) ≤ card headFresh.Com ^ headFresh.G.τ ∧
    headFresh.faker.stuck ≤ 1 / 2 ^ 1044 ∧
    (headFresh.ops.system headFresh.faker (Outer.numbered (S := headFresh.S) headFresh.R).hiding headFresh.co.once headFresh.t).Hides Pt.law
      fun q n => shared headFresh.co n 1 + n * headFresh.faker.stuck + 4 * (q + 2 * n * nv headFresh.S headFresh.R : ℝ) ^ 2 / 2 ^ 256 := by
  have st := leanFigure G (sent (sizes (2 ^ 48 / 9)) 256) 112 9 0 (by omega) (by omega) (by omega) le_rfl
    (Crt.exact_sets (9, 112) (by decide)).2.2.1 rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at st
  obtain ⟨a, b, c, d⟩ := headFresh.headed_ok (St := Unit) (W := Bits (Fin 8)) id (fun _ _ => True) (fun _ w => w) fun _ => ((), fun _ _ => ())
  have gr : tailRel.Graded (8 + 1) := ⟨graded.quad, fun _ _ _ _ w v =>
    ⟨.C (w (.inl (.inr 0))) + .X * .C (v (.inl (.inr 0))) + 1, by compute_degree!, fun t => by simp [tailRel, plain]; ring⟩⟩
  have ap : Apart headFresh.sa headFresh.co (2 ^ card headFresh.Head) (2 ^ 256) :=
    ⟨(bits 256).ge, (bits 256).ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))⟩
  have m : (2 ^ 256 : ℝ) ≤ card headFresh.Com ^ headFresh.G.τ := le_trans (by norm_num) (congrArg (· ^ 9) (bits 136)).ge
  exact ⟨⟨headFresh.faker⟩, id, a, b, c, by simpa using d, (zk_fresh.1 1).2 rfl, card_fin _, rfl, Crt.exact_9_112, gr, one_pos, ap, (bits 256).ge, m,
    (hashedStuck ..).trans_le st, leanHidesDirect headFresh _ _ _ _ _ _ (2 ^ 256) numbered_direct Crt.exact_9_112 gr trivial one_pos (by positivity) ap (bits 256).ge m⟩

abbrev shaped : Rel lean.S.K lean.S.Wit lean.S.Pad := lean.R
/-- Simulators, proofs and simulated proofs exist for both forms, and a fixed string has the spread 1. -/
theorem members : Nonempty (Faker lean.ops) ∧ Nonempty (lean.ops.Made lean.faker) ∧ Nonempty (Proof lean.ops) ∧
    Nonempty (Proof (lean.opsAt .plain)) ∧ Nonempty (Proof (wholeFresh.opsAt .plain)) ∧
    shaped.Holds ((), said) 1 ∧ (Outer.leak shaped).Spread 1 :=
  have π : Proof lean.ops := ⟨(), 0, 0, fun _ => 0, default, (), 0, (), nofun, 0, 1, ⟨0, by decide⟩⟩
  ⟨⟨lean.faker⟩, ⟨⟨fun _ => 0, π, fun _ => 0, fun _ => 0, Classical.arbitrary (Fin (2 ^ 32) → Fin (2 ^ 64) × G.Chal)⟩⟩, ⟨π⟩, ⟨π⟩,
    ⟨⟨fun _ => 0, 0, 0, [], default, (), 0, (), nofun, 0, 1, ⟨0, by decide⟩⟩⟩, holds, fun _ _ _ _ _ => by
      rw [ENNReal.ofReal_one, one_mul]; exact MeasureTheory.measure_mono fun _ => And.left⟩
/-- Tables on which each oracle has one value. -/
def level : (z : Pt (S := lean.S) lean.R lean.X) → z.Ans
  | .node .. => 1
  | .leaf .. => ((1, 1, 1) : Bits (Fin 136) × _)
  | .label .. => 1
  | _ => Classical.arbitrary _
theorem one_ne : (1 : G.Chal) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨⟨0, 0⟩, by decide⟩)
/-- At nine trees and 112 bits, some draws of the simulator have their hidden entries in these tables, beside the seeds that the
prover grows for the witness 1. -/
theorem explains_met : ∃ (s : lean.S.Leaves lean.S.Seed) (d : lean.S.Draws) (left : lean.S.Left),
    let v := val level (lean.ops.look ((), said) (0 : Bits (Fin 256)) 1 s d); let X := Ops.explain ((), said) 1 1 d left v
    lean.S.Exact ∧ shaped.Graded (lean.S.dm + 1) ∧ shaped.Holds ((), said) 1 ∧ (1 : lean.S.Chal) ≠ 0 ∧
    (∀ i, lean.S.lead i → ∑ j, lean.S.head (s i j) = (1 : Bits lean.S.Wit) ∘ .inl) ∧
    (∀ i, val level (lean.ops.leaf (0 : Bits (Fin 256)) i (part 1 i) (s i (part 1 i))) = X.1 i) ∧
    ∀ e, val level (lean.ops.hash (0 : Bits (Fin 256)) (fun i j => (v.t i j).1) e (v.lab e + lean.S.cut 1)) = X.2.2 e := by
  have hT : lean.ops.T.Correct fun _ => True :=
    leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial
  let s := val level (lean.ops.T.grow (0 : Bits (Fin 256)) (0 : Fin 9 → Bits (Fin 128)) 1)
  obtain ⟨y, e⟩ := (oneToOne _ _ _ _ lean.ops level ((), said) 1 (0 : Bits (Fin 256)) 1 s Crt.exact_9_112).2
    (fun _ => ((1, 1, 1) : Bits (Fin 136) × _), 0, 1)
  exact ⟨s, y.1, y.2, Crt.exact_9_112, graded, holds, one_ne, hT.sum _ _ _ _, fun i => (congrFun (congrArg (·.1) e) i).symm,
    fun k => (congrFun (congrArg (·.2.2) e) k).symm⟩
/-- Some opening has its hidden inner nodes in these tables, for the offset 1 and the challenge 1. -/
theorem opens_met : ∃ o, ∀ p : G.Inner, val level (if h : p.2.val < G.n p.1 then at' (R := lean.R) (X := lean.X)
    (.node (0 : Bits (Fin 256)) ⟨p.1, ⟨p.2, h⟩, G.path 1 p⟩ (1 + above G o p.1 (p.2 + 1))) else pure 0) = (leanHidden (Head := Fin 128) G 1 1 o).2 p := by
  obtain ⟨o, e⟩ := (leanOpens G (Fin 128) Empty Empty Unit Empty Unit (fun _ => Unit) 0 0 (fun _ _ _ _ _ => pure 0) 1 1).1.2 (0, 1)
  exact ⟨o, fun p => by rw [dif_pos p.2.2, e]; rfl⟩
theorem count_pos {P ι : Type} {hid : ι → Prop} {x} (h : ¬ hid x) : ∀ t : Tr P ι, x ∈ t.leaves → 0 < t.count hid
  | .leaf _, m => by cases List.mem_singleton.1 m; simp [Tr.count, h]
  | .node _ l r, m => by
    rw [Tr.count]; split
    · exact one_pos
    · exact (List.mem_append.1 m).elim (fun m => (count_pos h l m).trans_le (Nat.le_add_right ..))
        fun m => (count_pos h r m).trans_le (Nat.le_add_left ..)
theorem count_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.count hid ≤ t.leaves.length := by
  induction t with
  | leaf x => rw [Tr.count]; split <;> simp [Tr.leaves]
  | node p l r hl hr =>
    have : 0 < l.leaves.length := by clear hl hr; induction l <;> simp_all [Tr.leaves]
    rw [Tr.count]; split <;> simp only [Tr.leaves, List.length_append] <;> omega
/-- On one tree of 11 groups of 2^11 leaves each opening has a seed, so it is too long if none is allowed. It fits into 2^15 seeds,
and some tables hold its hidden nodes. -/
theorem wholeOpens_met (σ : wholeFresh.z.Salt) (c : wholeFresh.G.Chal) (u : wholeFresh.Rest) :
    ({ wholeFresh with cap := 0 } : Whole).cap < Whole.size (F := { wholeFresh with cap := 0 }) c ∧ Whole.size c ≤ wholeFresh.cap ∧
    ∃ (o : List wholeFresh.Seed) (g : (z : Pt (S := wholeFresh.S) wholeFresh.R wholeFresh.X) → z.Ans), o.length = Whole.size c ∧
      ∀ z v, (Whole.hidden σ c o u).2 z = some v → g z = v := by
  refine ⟨?_, ?_, List.replicate (Whole.size c) default, fun z => ((Whole.hidden σ c (List.replicate (Whole.size c) default) u).2 z).getD
    (Classical.arbitrary _), List.length_replicate, fun z v e => congrArg (Option.getD · (Classical.arbitrary z.Ans)) e⟩
  · let x : wholeFresh.Leaf := ⟨(0 : Fin 11), part c (0 : Fin 11) + 1⟩
    have h : ¬ Whole.hid c x := fun e => one_ne_zero (congrFun (add_eq_left.1 e) 0)
    exact (List.mem_append.1 (wholeFresh.formed.2.1 x)).elim (fun m => (count_pos h _ m).trans_le (Nat.le_add_right ..))
      fun m => (count_pos h _ m).trans_le (Nat.le_add_left ..)
  · have := List.Nodup.length_le_card wholeFresh.formed.1
    rw [List.length_append, card_leaves] at this
    exact (add_le_add (count_le ..) (count_le ..)).trans (this.trans (by decide : ∑ i : Fin 11, 2 ^ (Crt.depth 11 121 i - 1 + 1) ≤ 2 ^ 15))
/-- There no counter serves with chance 2^-1300 at most, for fresh and for derived coins. -/
theorem whole_stuck : wholeFresh.faker.stuck ≤ 1 / 2 ^ 1300 ∧ wholeShort.faker.stuck ≤ 1 / 2 ^ 1300 := by
  have e (F : Whole) : F.faker.stuck = (1 - valid F.G F.z (Fits F.G F.tree F.cap)) ^ F.z.counters := hashedStuck ..
  have n : Nat.card {c : wholeFresh.G.Chal // c ≠ 0 ∧ Fits wholeFresh.G wholeFresh.tree wholeFresh.cap c} = Nat.card wholeFresh.G.Chal - 1 := by
    have fit (c) : Fits wholeFresh.G wholeFresh.tree wholeFresh.cap c :=
      (wholeOpens_met (Classical.arbitrary _) c (Classical.arbitrary _)).2.1
    simp [fit, Fintype.card_subtype_compl]
  have b : Nat.card wholeFresh.G.Chal = 2 ^ 121 := (Crt.exact_sets (11, 121) (by decide)).2.2.1
  have v : valid wholeFresh.G wholeFresh.z (Fits wholeFresh.G wholeFresh.tree wholeFresh.cap) = 1 / 2 ^ 11 * ((2 ^ 121 - 1) / 2 ^ 121) := by
    rw [valid, n, b, show wholeFresh.z.num = 1 from rfl, show wholeFresh.z.den = 2 ^ 11 from rfl]; norm_num
  have s := pow_small (p := 1 / 2 ^ 11 * ((2 ^ 121 - 1) / 2 ^ 121)) (by norm_num) (by norm_num)
  rw [← v] at s
  exact ⟨(e _).trans_le s, (e _).trans_le s⟩
end Vrf.Vole.Witness.Hide
