import VrfRefine.AsconRing.Witness.PinsLax
/-! # Controls: code that leaks loses the games of secrecy -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val fixed_eq_val)
open Vrf.Math hiding val
variable {ω : setup.Outputs lanes In Bytes}
set_option exponentiation.threshold 300
/-- Control: a constant output is told from a uniform one with one challenge. -/
theorem constant_loses (c : strings.Code) (t : Tabs ω) (y : Out) :
    let S := (({ c with eval := fun _ _ => some y } : strings.Code).ring (Calls ω)).system 1 false
    let A : S.Tester := fun _ => .ask (.inr (.inr (0, empty))) fun r : Option Out => .ret (r = some y)
    Asks A 0 0 0 1 ∧ S.pseudorandom (.fixed t) (fun _ => unif Out) A = 1 - 1 / 2 ^ 256 := by
  intro S A
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ?_⟩
  have fresh (e) : System.Fresh (S := S) [] e :=
    ⟨fun ⟨_, a, b⟩ => by cases List.eq_nil_of_suffix_nil a; exact b.elim nofun nofun, fun _ => nofun⟩
  simp only [System.pseudorandom, System.test, System.tested, Quantum.Code.run, fixed_pr, Vrf.Math.fixed_seq, fixed_map, ← mean_ind_true, A,
    Prog.serve, fixed_ret, fixed_then, mean_bind, mean_map, fixed_pure, mean_pure, S, true_or, if_true, Bool.false_eq_true, false_or,
    reduceCtorEq, if_false, Option.elim, fixed_sample, fresh, implies_true, and_true, ind_true, mean_const, Option.some.injEq]
  rw [mean_ind_eq, unif_apply, card_out]
  norm_num
/-- The secret key, and then the proof. -/
def signed (s : strings.SK) (π : Slice U8) : Slice U8 :=
  .from ((Rust.arr 20#usize s).val ++ π.val.take 4428) (by
    have : 5000 ≤ Usize.max := by scalar_tac
    simp; omega)
/-- The crate with a prover that adds its key to each proof. -/
def signing (X : ascon_ring_vrf.Ext) (u : ascon_ring_vrf.params.Suite) : strings.Code := { code X u with
  prove := fun s l x m a => ((code X u).prove s l x m a).map fun r => (r.1.map (signed s), r.2) }
/-- One of two members proves, then the second proves on another input, and the attacker compares the first 20 bytes. -/
def compares (ω) (c : strings.Code) : (Fin 2 → strings.PK) → Prog _ ((c.ring (Calls ω)).Sides 2) Prop := fun pk =>
  let l := pk 0 :: List.replicate 1023 (pk 1)
  let head (r : Option (Option (Slice U8) × Unit)) := (r.bind (·.1)).map fun π => Rust.fixed 20 π.val
  .ask (.inr (.inr ((0, 1), l, empty, empty, ()))) fun r =>
    .ask (.inr (.inl (.act (.prove 1 l (.from [0#u8] (by scalar_tac)) empty ())))) fun r' => .ret (head r = head r')
theorem head_signed (s π) : Rust.fixed 20 (signed s π).val = s := by
  funext i
  have := congrFun (Rust.fixed_arr 20#usize s) i
  simp only [signed, Slice.from_val, Rust.fixed, Rust.fix, Rust.bytes, List.map_append] at this ⊢
  rw [List.getD_append _ _ _ _ (by simp), this]
theorem compares_side (c : strings.Code) (hk : c.keygen.map Prod.snd = unif (Fin 20 → Fin 256))
    (hp : ∀ s l x m, ∀ r ∈ (c.prove s l x m ()).support, (r.1.map fun π => Rust.fixed 20 π.val) = some s) (t : Tabs ω) (b) :
    ((c.ring (Calls ω)).system 2 false).real (.fixed t) (((c.ring (Calls ω)).side 2 b).run (compares ω c)) = if b then 1 else 1 / 2 ^ 160 := by
  have m (k k' : strings.PK) : k' ∈ k :: List.replicate 1023 k' := List.mem_cons_of_mem _ (List.mem_replicate.2 ⟨by decide, rfl⟩)
  have ne : empty ≠ .from [0#u8] (by scalar_tac) := fun e => by simpa [empty] using congrArg (fun s : Slice U8 => s.val.length) e
  have M (i j) : (c.ring (Calls ω)).Matched 2 [((1, 1), .from [0#u8] (by scalar_tac)), ((i, j), empty)] := by
    simpa [Vrf.Core.Ring.Matched] using ⟨fun h => (ne h.symm).elim, fun h => (ne h).elim⟩
  have e : ((c.ring (Calls ω)).system 2 false).real (.fixed t) (((c.ring (Calls ω)).side 2 b).run (compares ω c)) =
      (mean (each 2 fun _ => c.keygen) fun a => ind ((a (if b then 1 else 0)).2 = (a 1).2)).toReal := by
    cases b <;> simp only [System.real, System.bare, Vrf.Core.Ring.side, compares, Quantum.Code.run, fixed_pr, Vrf.Math.fixed_seq,
      ← mean_ind_true, Prog.serve, fixed_ret, fixed_then, mean_bind, mean_pure, m, List.mem_cons_self, and_self, if_true,
      M, and_true, call, Prog.map_eq, Prog.bind, Prog.ask_seq, Prog.ret_seq, Prog.pure_eq, Bool.false_eq_true, if_false, fixed_sample, fixed_each] <;>
    exact congrArg ENNReal.toReal (mean_congr _ fun a _ => (mean_congr _ fun r hr => (mean_congr _ fun r' hr' =>
      ind_congr (((hp _ _ _ _ _ hr).congr (hp _ _ _ _ _ hr')).trans (Option.some_inj.trans (by simp)))).trans (mean_const ..)).trans (mean_const ..))
  rw [e]
  cases b
  · have k (s) : mean c.keygen (fun a => ind (s = a.2)) = (2 ^ 160 : ENNReal)⁻¹ := by
      rw [← mean_map c.keygen Prod.snd fun a => ind (s = a), hk, funext fun a => ind_congr (eq_comm (a := s) (b := a))]
      refine (mean_ind_eq ..).trans ((unif_apply (α := Fin 20 → Fin 256) s).trans ?_)
      norm_num
    simp only [each, mean_bind', mean_pure', Bool.false_eq_true, if_false, Fin.cons_zero, Fin.cons_one, k, mean_const]
    norm_num
  · simp
/-- Control: the crate with a prover that adds its key loses left-or-right anonymity with two requests, and one of the two players
made from this attacker tells the real game from the ideal one. -/
theorem signing_loses (ω u) (F : Tabs ω → ascon_ring_vrf.Ext) (c : strings.Code) : let S t := (signing (F t) u).ring (Calls ω)
    Asks (compares ω c) 0 0 0 2 ∧ (∀ t, (S t).anonymous 2 (.fixed t) (compares ω c) = 1 - 1 / 2 ^ 160) ∧
    ∃ A : strings.Player (Calls ω) 2 Prop, Asks A 0 0 0 2 ∧ (1 - 1 / 2 ^ 160) / 2 ≤ |∫ t, ((S t).system 2 false).real (.fixed t) A ∂uniform ω -
      (design.hashes Out).Pr (((strings.blind (rings.blind Out 2) c).game (unif Out)).run (fun pk => turn (A pk)) ())| := by
  intro S
  have p : Asks (compares ω c) 0 0 0 2 := fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have v (t b) : ((S t).system 2 false).real (.fixed t) (((c.ring (Calls ω)).side 2 b).run (compares ω c)) = if b then 1 else 1 / 2 ^ 160 := by
    rw [← Wire.side_code c (signing (F t) u)]
    refine compares_side _ (by simp only [signing, code]; erw [PMF.map_comp]; exact PMF.map_id _) (fun s l x m r h => ?_) t b
    obtain ⟨r, j, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 j
    exact congrArg some (head_signed ..)
  refine ⟨p, fun t => (Wire.anonymous_eq c (signing (F t) u) (.fixed t) _).trans (by rw [v, v]; rfl), ?_⟩
  have : IsProbabilityMeasure (uniform ω) := by unfold uniform; infer_instance
  have e := ideal_sides c (compares ω c)
  by_contra! h
  have h₁ := h _ (side_asks c true p)
  have h₀ := h _ (side_asks c false p)
  simp only [v, integral_const, probReal_univ, one_smul, if_true, Bool.false_eq_true, if_false] at h₁ h₀
  unfold ideal at e
  rw [e] at h₁
  linarith [(abs_lt.1 h₁).2, (abs_lt.1 h₀).1]
end VrfRefine.AsconRing
