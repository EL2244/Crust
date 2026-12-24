import Vrf.Vole.Endings.Main
import Vrf.Vole.Witness.Heap
import Vrf.Vole.Sound.Witness.Page
import Vrf.Vole.Hide.Main
/-! # One hash: the set of ref.py for Ascon, and pins

Eleven groups of 2^11 leaves in one heap, a hash of 137 bits, openings of at most 106 seeds, and a salt of 128 bits. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Vrf.Math Vrf.Ring.Code
namespace Witness
@[reducible] def ref : Whole :=
  { G := G₁, Tail := Fin 832, Pad := Empty, Com := Bits (Fin 256), dm := 8, ln := 4,
    z := ⟨Bits (Fin 128), Unit, Bits (Fin 256), Unit, 2 ^ 32, 2 ^ 128, 2 ^ (128 + 9), false, true⟩, co := .derived (), t := 4,
    Seed := Bits (Fin 128), P := ℕ, R := Real.high (.inr 0), sa := .hashed, tree := (heap 2, heap 3), cap := 106, formed := formed }
theorem ref_bits {i : Fintype G₁.Chal} : @card _ i = 2 ^ 121 := (@Nat.card_eq_fintype_card _ i).symm.trans exact₁.2
def cut : Fin (2 ^ 128) ≃ Fin (2 ^ 7) × G₁.Chal := equivOfCardEq (by rw [card_prod, ref_bits, card_fin, card_fin, ← pow_add])
abbrev refEnd : Ending ref.X := .one (2 ^ 7) cut
abbrev refOuter := Outer.fixed (S := ref.S) ref.R ((), fun _ _ => ())
theorem ref_ok : refEnd.Ok (S := ref.S) ref.R := show 2 * max 2 (8 + 1) < card (Gf 128) by rw [Real.card_gf]; norm_num
theorem ref_true : ref.R.Holds ((1 : Gf 128), (), fun _ _ => ()) 1 := fun _ => ⟨nofun, fun _ _ k => by
  rcases k with _ | k
  · show algebraMap F2 (Gf 128) 1 ^ 9 - 1 = 0; simp
  · show algebraMap F2 (Gf 128) 1 ^ 2 - algebraMap F2 (Gf 128) 1 = 0; simp⟩
theorem of_many (F : Whole) (μ : Ending F.X) {St W K : Type} (U : Outer (S := F.S) F.R St W K) {a s : ℕ} (n : F.z.num ≤ F.z.den)
    (h : a ≤ Nat.card {c : F.G.Chal // c ≠ 0 ∧ Fits F.G F.tree F.cap c}) (t : ∀ c, c ≠ 0 → μ.takes c)
    (r : s * 0.6932 ≤ F.z.counters * (F.z.num / F.z.den * (a / card F.G.Chal) : ℝ)) : (F.fakerAt μ).stuck ≤ 1 / 2 ^ s ∧
    (μ.Ok (S := F.S) F.R → F.G.Exact → F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
      (F.systemAt μ U).Complete Pt.law fun q => (q + 1) / 2 ^ s) := by
  have p := Ending.portion_le_one (μ.Valid (Fits F.G F.tree F.cap))
  have : (a : ℝ) ≤ Nat.card {c : F.G.Chal // μ.takes c ∧ Fits F.G F.tree F.cap c} := Nat.cast_le.2 (h.trans
    (Nat.card_le_card_of_injective (f := Subtype.map id fun c k => ⟨t c k.1, k.2⟩) (Subtype.map_injective _ Function.injective_id)))
  have rate := pow_le_of_rate (n := F.z.counters) (r.trans (by rw [endValid F.S F.X μ _ n, portion]; gcongr)) p
  exact ⟨(endStuck.2 F μ).trans_le rate, fun a b c d e Q RQ E B q hB => (wholeEndComplete F μ _ _ _ U a b c d e Q RQ E B q hB).trans
    ((mul_le_mul (by exact_mod_cast min_le_left ..) rate (pow_nonneg (sub_nonneg.2 p) _) (by positivity)).trans_eq (mul_one_div ..))⟩
/-- Extraction with 2.25 N/2^128, completeness with (q + 1)/2^173, and hiding, where up to four statements share a salt. -/
theorem ref_holds :
    (ref.systemAt refEnd refOuter).Extracts Pt.law (fun q n m => let N : ℝ := q + (n + m) * nv ref.S ref.R
      2.25 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256) ∧
    (ref.systemAt refEnd refOuter).Complete Pt.law (fun q => (q + 1) / 2 ^ 173) ∧
    (ref.systemAt refEnd refOuter.hiding).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv ref.S ref.R
      12 * N / 2 ^ 128 + (q + n).choose 5 / 2 ^ 512 + n / 2 ^ 173 + 4 * N ^ 2 / 2 ^ 256 := by
  have bits (k : ℕ) : (card (Bits (Fin k)) : ℝ) = 2 ^ k := by simp [ZMod.card]
  have rate := of_many ref refEnd refOuter (s := 173) (by decide) many_fit (fun _ _ => trivial) (by
    generalize h : @card ref.G.Chal (_) = n
    rw [h.symm.trans ref_bits]; norm_num)
  refine ⟨fun G α RG E X q n m f => ?_, rate.2 ref_ok exact₁.1 (Real.high_graded _)
    (fun _ _ k _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact k) (fixed_carries (S := ref.S) _),
    fun Q RQ E B q n hB => (wholeEndHidesShort ref _ _ _ _ _ _ _ (2 ^ 256) () ref_ok ((directCases _ _).2 _) exact₁.1 (Real.high_graded _)
      rfl rfl rfl (by decide) (by positivity) (bits 256).ge (le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))
      (congrArg (· ^ 11) (bits 256)).ge) Q RQ E B q n hB).trans ?_⟩
  · have := wholeOneAt ref 121 9 (2 ^ 7) cut ⟨Real.card_gf, rfl, ref_bits, (Real.card_bits 256).ge, exact₁.1.inj⟩ rfl rfl (.inl rfl)
      (Real.card_bits _).ge (by norm_num) (Real.high_graded _) fun _ _ _ _ _ h i => sub_eq_zero.1 (h (some i))
    exact (this.2.1 (Real.high_flat _) _ G α RG E X q n m f).trans (this.2.2 (by decide) _ (by positivity))
  · have m : min ((2 : ℝ) ^ card ref.Tail) (card ref.Seed : ℝ) = 2 ^ 128 :=
      (min_eq_right ((bits 128).trans_le (pow_le_pow_right₀ one_le_two (show 128 ≤ card (Fin 832) by simp)))).trans (bits 128)
    have s : (card ref.z.Salt : ℝ) ^ ref.t = 2 ^ 512 := (congrArg (· ^ 4) (bits 128)).trans (by rw [← pow_mul])
    have t : (3 * ref.t : ℝ) = 12 := show (3 * (4 : ℕ) : ℝ) = 12 by norm_num
    simp only [m, s, t, show ref.t + 1 = 5 from rfl]
    gcongr
    exact (mul_le_mul_of_nonneg_left rate.1 n.cast_nonneg).trans_eq (mul_one_div ..)
theorem zero_fits : Fits G₁ (heap 2, heap 3) 106 0 := by
  let hid (x : Leaf) : Prop := x.2 = part (0 : G₁.Chal) x.1
  have low (x j) (e : hid x) : Under (1408 / 2 ^ j) (spotOf x) := by
    have : num x.2 = 0 := by
      rw [e, show part (0 : G₁.Chal) x.1 = idx 0 from funext fun t => (dif_pos trivial).trans (by simp [idx, Math.bit]), num_idx, Nat.zero_mod]
    have := x.1.2
    exact ⟨4 + j, by rw [pow_add, ← Nat.div_div_eq_div_mul, show spotOf x / 2 ^ 4 = 1408 by unfold spotOf; omega]⟩
  have clear (p) (a : 0 < p) (b : p < 22528) (n : ∀ x, hid x → ¬ Under p (spotOf x)) : (heap p).count hid = 1 := by
    rw [heap_node ⟨a, b⟩ rfl rfl, Tr.count, ← heap_node ⟨a, b⟩ rfl rfl, if_pos fun x m e => n x e ((mem_leaves a (by omega) x).1 m)]
  have down (j) (h : j ≤ 9) : (heap (1408 / 2 ^ j)).count hid ≤ 16 + 2 * j := by
    induction j with
    | zero =>
      have := count_heap hid 4 1408 (by norm_num)
      have : ∀ k, inner 4 k ≤ 15 := fun k => (Finset.sum_le_sum fun _ _ => min_le_left ..).trans (by decide)
      have := this ((heap 1408).leaves.countP fun x => @decide (hid x) (propDecidable _))
      show (heap 1408).count hid ≤ 16
      omega
    | succ j ih =>
      have ih := ih (by omega)
      have low := (low · j)
      have : 0 < 1408 / 2 ^ j / 2 ∧ 1408 / 2 ^ j ≤ 1408 := ⟨(by decide : ∀ j < 9, 0 < 1408 / 2 ^ j / 2) j h, Nat.div_le_self ..⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      generalize 1408 / 2 ^ j = c at *
      rw [heap_node (p := c / 2) (by omega) rfl rfl, Tr.count]
      split
      · omega
      rcases Nat.mod_two_eq_zero_or_one c with e | e
      · rw [clear (2 * (c / 2) + 1) (by omega) (by omega) fun x a => Under.apart this.1 (by convert low x a; omega),
          show 2 * (c / 2) = c by omega]; omega
      · rw [clear (2 * (c / 2)) (by omega) (by omega) fun x a u => Under.apart this.1 u (by convert low x a; omega),
          show 2 * (c / 2) + 1 = c by omega]; omega
  have a : (heap 2).count hid ≤ 34 := down 9 le_rfl
  have b := clear 3 (by omega) (by omega) fun x e => Under.apart one_pos (low x 9 e)
  show (heap 2).count hid + (heap 3).count hid ≤ 106
  omega
/-- On some tables the prover returns a proof with Δ = 0. It is accepted, and the verifier of Statement/Protocol.lean refuses it. -/
theorem zero_taken : ∃ g π, some π ∈ (fixed g (refEnd.prove (ref.opsAt refEnd) ((1 : Gf 128), (), fun _ _ => ()) 1)).support ∧
    π.later.c = 0 ∧ fixed g (refEnd.verify (ref.opsAt refEnd) (1 : Gf 128) π) = .pure true ∧
    val g ((ref.opsAt refEnd).verify (1 : Gf 128) π) = false := by
  let y := cut.symm (0, 0)
  let g : (z : Pt (S := ref.S) ref.R ref.X) → z.Ans := fun | .grind .. => y.castLE (by decide) | _ => Classical.arbitrary _
  have last (h i) : val g ((ref.opsAt refEnd).C.last h i) = some 0 :=
    (refEnd.val_last g h i).trans ((if_pos y.2).trans (congrArg some ((dif_pos y.2).trans (congrArg Prod.snd (cut.apply_symm_apply _)))))
  have hT : (ref.opsAt refEnd).T.Correct (Fits G₁ (heap 2, heap 3) 106) :=
    wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _
  have hO : (ref.opsAt refEnd).Plain := hashed_plain refEnd.plain_chain
  have m := val_mem_fixed g (refEnd.prove (ref.opsAt refEnd) ((1 : Gf 128), (), fun _ _ => ()) 1)
  cases h : val g (refEnd.prove (ref.opsAt refEnd) ((1 : Gf 128), (), fun _ _ => ()) 1) with
  | none =>
    simp only [Ending.prove_draft, val_bind, val_map, Option.map_eq_none_iff] at h
    have := (refEnd.val_search _).2 h ⟨0, by decide⟩ (List.mem_finRange _) 0 (last ..) trivial
    exact absurd ((hT.some ..).2 zero_fits) (by rw [this]; nofun)
  | some π =>
    have a := refEnd.accepts hT hO exact₁.1 (Real.high_graded _) (refEnd.wide ref_ok exact₁.1.inj) ref_true (h ▸ m)
    have z : π.later.c = 0 := by
      obtain ⟨_, _, y, hy, rfl⟩ := refEnd.mem_prove hT hO (h ▸ m)
      have := Option.some.inj (((refEnd.val_search _).1 y hy).1.symm.trans (last ..))
      simpa [Ops.draft, Chain.talk] using this
    refine ⟨g, π, h ▸ m, z, a, ?_⟩
    simp only [Ops.verify, val_bind]
    split
    · exact Bool.eq_false_iff.2 fun k => ((Chain.val_accepts ..).1 k).1 z
    · rfl
end Witness

/-! ## Pins -/
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- What the verifier of an ending accepts, exactly. -/
theorem pin_verifyAt (μ : Ending X) {Z St W K : Type} {V : Z → Type} (O : Ops R Z V) (F) (U : Outer R St W K) (once t g s π) :
    val g ((μ.system O F U once t).verify s π) = true ↔ U.fits s π.later.m1 ∧ let σ := val g (O.salt (U.st s) π.sent)
      ∃ f q, val g (O.recover σ π) = some (f, q) ∧ (π.later.c ≠ 0 ∨ ∃ k e, μ = .one k e) ∧
        val g (O.C.last (O.C.h₃ g (U.st s) σ f q π.later) π.later.ctr) = some π.later.c := by
  have t : μ.takes π.later.c ↔ π.later.c ≠ 0 ∨ ∃ k e, μ = .one k e := by cases μ <;> simp [Ending.takes]
  simp only [Ending.system, val_ite, μ.verify_eq, val_bind]
  by_cases h : U.fits s π.later.m1
  · rcases e : val g (O.recover (val g (O.salt (U.st s) π.sent)) π) with _ | ⟨f, q⟩
    · simp [h]
    · simp only [h, if_true, true_and, val_bind, val_map, Chain.val_replay, decide_eq_true_eq, t]
      exact ⟨fun k => ⟨f, q, rfl, k⟩, fun ⟨_, _, e, k⟩ => by cases e; exact k⟩
  · simp [h]
/-- With no third hash the counters are tried at the digest of the last message. With one hash a counter is one call. -/
theorem pin_chains (g : (z : Pt R X) → z.Ans) : (∀ s σ f q π, ((Ending.two).chain R).h₃ g s σ f q π =
      (((Ending.two).chain R).stage g s σ f q π R.more).1) ∧
    ∀ k e h i, (((Ending.one k e).chain R).last h i).Calls (fun _ => true) 1 ∧ ∀ c, val g (((Ending.one k e).chain R).last h i) = some c ↔
      ∃ p : (g (.grind h i)).val < X.num, (e ⟨_, p⟩).2 = c :=
  ⟨fun _ _ _ _ _ => rfl, fun k e h i => ⟨(Prog.Calls.call_one _).map, fun c => by
    rw [Ending.val_last, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨p, a⟩ => ⟨p, (dif_pos p).symm.trans a⟩, fun ⟨p, a⟩ => ⟨p, (dif_pos p).trans a⟩⟩⟩⟩
/-- At Δ = 0 the form of x² + x is q². -/
theorem pin_top {K : Type} [Field K] [Fintype K] (h : 2 < card K) (q : Unit → K) :
    homog 2 (fun x : Unit → K => x () ^ 2 + x ()) q 0 = q () ^ 2 := by
  rw [homog, if_pos rfl, along, ← Lagrange.eq_interpolate_of_eval_eq (f := .C (q () ^ 2) * .X ^ 2 + .C (q ()) * .X) _ (Set.injOn_id _)
    (lt_of_le_of_lt (b := 2) (by compute_degree!) (by exact_mod_cast h)) fun t _ => by simp; ring]
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; simp
instance : Nonempty (Ending X) := ⟨.plain⟩
end Vrf.Vole
