import Vrf.Vole.QuantumHide.Figures
/-! # The gaps in numbers, for any relation and any set of statements -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom Witness Quantum
open Vrf.Qrom.Normal.Trees.Witness (finite_pt)
attribute [local implicit_reducible] hashed hashedFaker
/-- The sizes: a head of 128 bits, nine trees or more, no further round, and 2^32 counters with the test of lean.py at 109 to
128 challenge bits and degree at most 9. -/
structure Sized (F : LeanForm) : Prop where
  (head : card F.Head = 128) (trees : 9 ≤ F.G.τ) (depths : ∑ i, (F.G.n i + 1) ≤ 128) (com : 2 ^ 128 ≤ card F.Com) (more : F.R.more = 0)
  test : ∃ b d, 109 ≤ b ∧ b ≤ 128 ∧ 0 < d ∧ d ≤ 9 ∧ Nat.card F.G.Chal = 2 ^ b ∧ F.z.counters = 2 ^ 32 ∧ F.z.num = 2 ^ (b - 64) / d ∧
    F.z.den = 2 ^ 64
theorem Sized.stuck {F : LeanForm} (s : Sized F) (C d n) :
    (leanFaker F.G F.z (R := F.R) (Com := F.Com) (dm := F.dm) (ln := F.ln) C d n F.sa F.co).stuck ≤ 1 / 2 ^ 1044 := by
  obtain ⟨b, k, b1, b2, k1, k2, c, h1, h2, h3⟩ := s.test
  have := leanFigure F.G (sizes F.z.num) b k 0 b1 b2 k1 k2 c rfl h2 rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, Vole.valid] at this
  dsimp only at this
  rw [← h1, ← h3] at this
  exact (hashedStuck ..).trans_le this
/-- **Keyed coins,** with a salt that names the statement on a running transcript, and with a hashed salt and digests. -/
theorem figure_any (F : LeanForm) (s : Sized F) (f : F.Fine) {r κ} (co : F.co = .keyed r κ) (key : card F.z.Key = 2 ^ 256) :
    (∀ name e, F.sa = .direct name → let C := running (S := F.S) F.R F.X e
      Small (S := F.S) (leanFaker F.G F.z C e rfl F.sa F.co) (F.tells C _)) ∧
    (F.sa = .hashed → F.z.covers → card F.z.Salt = 2 ^ 256 → card F.z.D = 2 ^ 256 → Small (S := F.S) F.faker (F.tells _ _)) := by
  have l : F.co.load = 1 / 2 ^ 256 := by rw [co, Coins.load, key]; norm_num
  refine ⟨fun name e sa => lean_small (leanRuns F e f (by rw [sa])) (tiny (s.stuck ..)) fun _ _ n W' u w hW n0 hn _ _ => ?_,
    fun sa cov salt D => lean_small (leanSalted F 128 f cov (s.head ▸ s.com)).2 (tiny (s.stuck ..)) fun _ _ n W' u w hW n0 hn w' hW' => ?_⟩
  · have m : meet F.sa F.co n W' = 0 := by rw [sa, co]; exact add_zero _
    have c : (2 : ℝ) ^ 128 ≤ card F.Com ^ F.G.τ := by
      exact_mod_cast s.com.trans (Nat.le_self_pow (by have := s.trees; omega) _)
    have := runs_le u w hW n0 hn
    rwa [m, l, s.head, max_eq_left (one_div_le_one_div_of_le (by positivity) c), add_zero, mul_one_div]
  · have m : meet F.sa F.co n W' = W' ^ 2 / 2 ^ 256 := by
      rw [sa, co]; refine (zero_add _).trans ?_; rw [salt]; norm_num
    obtain ⟨a, b⟩ := leanSizes F s.head s.trees s.depths salt
    have := salted_le a (b.trans (pw (by omega))) l.le u w hW n0 hn (m.trans_le ((met w' hW').trans (pw (by omega))))
    rw [s.head, s.more, D]; exact_mod_cast this
/-- **Derived coins:** at q d n ≤ 2^110, d ≤ 2^20, h ≤ 2^64 and n ≤ 2^40 the gap is at most 2049 √P + 2^-57 for the finder's chance P,
which is below 2^-17 at P = 2^-58. -/
theorem derived_any (F : LeanForm) [Fintype F.R.St] (s : Sized F) {r} (f1 : F.G.Exact) (f2 : F.R.Graded (F.dm + 1))
    (f3 : Finite (Pt (S := F.S) F.R F.X)) (co : F.co = .derived r) (sa : F.sa = .hashed) (salt : (2 ^ 256 : ℝ) ≤ card F.z.Salt)
    (D : (2 ^ 256 : ℝ) ≤ card F.z.D) {G : Type} {RG : G → Type} (E : Env G RG) (wit : Wits (S := F.S) F.R RG) (A : Foe F (RG := RG))
    (q d h n : ℕ) (hE : Math.Steady E) (hw : wit.Valid) (hA : A.Meets hashC (Law.Plain oraC · 1) q d h)
    (hn : Law.Calls proveC (A.tree ()).skel n) (a : q * d * n ≤ 2 ^ 110) (b : d ≤ 2 ^ 20) (c : h ≤ 2 ^ 64) (e : n ≤ 2 ^ 40) :
    let P := anew F E wit r (finder wit (Pt.salt (S := F.S) · r) A)
    let gap := |(rom E Pt.law).Pr ((A.shadow ()).via (proving wit F.ops.prove)) - anew F E wit r (A.shadow ())|
    gap ≤ 2049 * √P + 1 / 2 ^ 57 ∧ (P ≤ 1 / 2 ^ 58 → gap ≤ 1 / 2 ^ 17) := by
  intro P gap
  have m : ((F.R.more : ℕ) : ℝ) = (0 : ℕ) := by rw [s.more]
  have t := leanDerived F r G RG E wit A q d h n (2 ^ 256) f1 f2 f3 co sa (by positivity) salt D hE hw
    (by convert hA using 4 with x _ x <;> cases x <;> rfl) (by convert hn using 2 with x; cases x <;> rfl)
  simp only [m] at t
  have k : gap ≤ 2049 * √P + 1 / 2 ^ 57 := t.trans
    (derived_le (u := F.faker.stuck) d.cast_nonneg h.cast_nonneg n.cast_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ((s.stuck ..).trans (pw (by omega))) (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast e))
  refine ⟨k, fun hP => k.trans ?_⟩
  have : √P ≤ 1 / 2 ^ 29 := Real.sqrt_le_iff.2 ⟨by positivity, hP.trans (by norm_num)⟩
  norm_num at this ⊢; linarith

/-! ## The premises hold with statements of 1,024 bits -/
abbrev Text := Bits (Fin 1024)
/-- All bits are bits, and the first is that of the statement. -/
abbrev wide : Rel G.K (Fin 128 ⊕ Fin 8) Empty :=
  plain (St := Text) (fun _ (k : Fin 128 ⊕ Fin 8) x => x k * x k + x k) fun s (_ : Unit) x => x (.inl 0) + algebraMap F2 G.K (s 0)
theorem wide_graded : wide.Graded (8 + 1) where
  quad s m k w v := graded.quad () m k w v
  high s _ _ _ w v := ⟨.C (w (.inl (.inl 0))) + .X * .C (v (.inl (.inl 0))) + .C (algebraMap F2 G.K (s 0)), by compute_degree!,
    fun t => by simp [wide, plain]; ring⟩
@[reducible] def many (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting Text z.Sent z.Salt) : LeanForm :=
  { G, Tail := Fin 8, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, z, co, t := 1, Head := Fin 128, R := wide, sa }
theorem many_sized {z co sa} (h1 : z.counters = 2 ^ 32) (h2 : z.num = 2 ^ 48 / 9) (h3 : z.den = 2 ^ 64) : Sized (many z co sa) :=
  ⟨card_fin _, le_rfl, show ∑ i, (G.n i + 1) ≤ 128 by decide, by simp [ZMod.card], rfl, 112, 9, by omega, by omega, by omega, le_rfl,
    (Crt.exact_sets (9, 112) (by decide)).2.2.1, h1, h2, h3⟩
theorem many_finite {z co sa} : Finite (Pt (S := (many z co sa).S) (many z co sa).R (many z co sa).X) :=
  @finite_pt _ _ _ (inferInstanceAs (Finite Text)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) inferInstance
    (inferInstanceAs (Finite (Option _)))
abbrev Spoken := Script (S := py.S) wide (Text × Unit)
instance : Finite Spoken := inferInstanceAs (Finite ((Text × (Text × Unit) × py.S.First × Unit) ×
  Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 8 → G.K) × G.K)))
instance : Fintype Spoken := Fintype.ofFinite _
instance : Nonempty Spoken := ⟨(((0 : Text), ((0 : Text), ()), (0, 0, 0), ()), none, fun _ => none, none)⟩
abbrev manyRun := many ⟨Text × Unit, Unit, Spoken, Long, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ (.keyed () 0) (.direct (.refl _))
abbrev manyHash := many ⟨Long, Unit, Long, Long, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ (.keyed () 0) .hashed
abbrev manyPy := many (sizes (2 ^ 48 / 9)) (.derived ()) .hashed
/-- The premises hold at nine trees and 112 bits in all three cases, and each statement whose first bit is 1 can be served. -/
theorem any_met : (Sized manyRun ∧ manyRun.Fine ∧ card manyRun.z.Key = 2 ^ 256 ∧
      Nonempty (Script (S := manyRun.S) manyRun.R manyRun.z.Salt ↪ manyRun.z.D)) ∧
    (Sized manyHash ∧ manyHash.Fine ∧ card manyHash.z.Key = 2 ^ 256 ∧ manyHash.z.covers ∧ card manyHash.z.Salt = 2 ^ 256 ∧
      card manyHash.z.D = 2 ^ 256) ∧
    (Sized manyPy ∧ manyPy.G.Exact ∧ manyPy.R.Graded (manyPy.dm + 1) ∧ Finite (Pt (S := manyPy.S) manyPy.R manyPy.X) ∧
      (2 ^ 256 : ℝ) ≤ card manyPy.z.Salt ∧ (2 ^ 256 : ℝ) ≤ card manyPy.z.D) ∧
    ∀ {Q : Type} {RG : Q → Type}, Wits.Valid (S := py.S) (R := wide) (RG := RG)
      fun s : Text => pure (if s 0 = 1 then some (1, (), fun _ _ => ()) else none) := by
  have c : card Long = 2 ^ 256 := by simp [ZMod.card]
  refine ⟨⟨many_sized rfl rfl rfl, ⟨Crt.exact_9_112, wide_graded, many_finite, trivial⟩, c, ⟨.refl _⟩⟩,
    ⟨many_sized rfl rfl rfl, ⟨Crt.exact_9_112, wide_graded, many_finite, trivial⟩, c, rfl, c, c⟩,
    ⟨many_sized rfl rfl rfl, Crt.exact_9_112, wide_graded, many_finite, (bits 256).ge, (bits 256).ge⟩, fun s => ⟨trivial, fun y e => ?_⟩⟩
  obtain ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e
  clear e; cases b
  exact ⟨fun x => ⟨(holds x).1, fun _ _ _ => by simp [wide, plain, up, a, add_self2]⟩, fun _ e => one_ne_zero (congrFun e (0 : Fin 128))⟩
end Vrf.Vole.QHide
