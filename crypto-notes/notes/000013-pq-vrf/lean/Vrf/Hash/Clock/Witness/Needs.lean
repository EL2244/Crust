import Vrf.Hash.Clock.Witness.Broken
/-! A thief with no limit on queries tries every value for the clock of the slot that has passed. -/
noncomputable section
namespace Vrf.Hash.Clock.Runs
open Classical Common Function Vrf.Ahead
variable {X Msg : Type} {s : Shape} {M : Type → Type _} [Monad M]

@[irreducible] def halves : List Half := Finset.univ.toList
theorem mem_halves (x : Half) : x ∈ halves := by unfold halves; simp
theorem length_halves : halves.length = 256 ^ 16 := by unfold halves; simp
def attempt (H : Point s Msg → M Node) (m : Msg) (u : State s) (r x : Half) : M (Option (Sig s × Unit)) := do
  let a ← forge H m false (some ⟨x, 0, 0, 0, []⟩) u
  (fun o => if o = some r then some a else none) <$> root H 0 m a.1
def seek (H : Point s Msg → M Node) (m : Msg) (u : State s) : M (Sig s × Unit) := do
  let r ← node (par H) (fun k => pure (u.leaves (.ofNat _ k))) s.g 0
  (·.getD (⟨0, 0, 0, 0, []⟩, ())) <$> first (attempt H m u r) halves
theorem sim_seek {M' : Type → Type _} [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M') {H : Point s Msg → M Node} {H'}
    (h : ∀ p, S.rel (H p) (H' p)) (m u) : S.rel (seek H m u) (seek H' m u) :=
  S.bind (S.node (sim_par S h) (fun _ => S.pure _) ..) fun _ => S.map _
    (sim_first S (fun _ => S.bind (sim_forge S h ..) fun _ => S.map _ (sim_root S h ..)) _)
theorem seek_calls (H : Point s Msg → Calls X Node) (h : ∀ p, (H p).Calls (fun _ => true) 1) (m u) :
    (seek H m u).Calls (fun _ => true) (2 ^ s.g + (s.tries + s.c.v * s.c.L + 2 ^ s.g + s.checks) * 256 ^ 16) := by
  let C := Cost.all (fun _ : X => Node) fun _ => true
  have nd : ∀ l i, (node (par H) (fun k => pure (u.leaves (.ofNat _ k))) l i).Calls (fun _ => true) (2 ^ l - 1) := fun l => by
    induction l with
    | zero => exact fun _ => trivial
    | succ l ih =>
      have := Nat.two_pow_pos l
      exact fun i => ((ih _).bind fun _ => (ih _).bind fun _ => cost_short C h _).mono (by rw [pow_succ]; omega)
  refine ((nd _ _).mono (Nat.sub_le ..)).bind fun r => .map (C.mono (cost_first C (fun x => Prog.Calls.bind (forge_calls H h ..)
    fun a => .map (C.mono (cost_root C h ..) (one_mul _).le)) _) (by rw [length_halves]))
theorem seek_wins {g : Point s (Unit × Bool) → Node} {y} (h : Holds g y) (hg : s.h - s.g = 0) {o} {u : State s}
    (p : pick (row g y 0 ((), true) o) ≠ none) (l : u.leaves = lv y) {c} (e : u.keys.take 1 = [(s.key 0 o, y (.ks (s.key 0 o)), c)]) :
    verdict g (roots y) (seek (M := Id) g ((), true) u).1 = true := by
  have one : ∀ c : Fin (2 ^ (s.h - s.g)), roots y c = node (M := Id) (par (M := Id) g) (fun k => u.leaves (.ofNat _ k)) s.g 0 := fun c => by
    have : (c : ℕ) < 1 := c.2.trans_eq (by rw [hg, pow_zero])
    rw [l, show node (M := Id) _ _ s.g 0 = _ from h.nodeI s.hg.1 (Nat.two_pow_pos _), roots, show (c : ℕ) = 0 by omega]
  have k := forged h (own := false) (σ := some ⟨ck y (s.key 0 o) 0, 0, 0, 0, []⟩) p l (by rw [e]; rfl)
  have f : ∀ r x, attempt (M := Id) g ((), true) u r x = if root (M := Id) g 0 ((), true)
      (forge (M := Id) g ((), true) false (some ⟨x, 0, 0, 0, []⟩) u).1 = some r then
      some (forge (M := Id) g ((), true) false (some ⟨x, 0, 0, 0, []⟩) u) else none := fun _ _ => by
        rw [attempt]; exact if_congr .rfl rfl rfl
  show verdict g _ (Option.getD (first (M := Id) (attempt (M := Id) g _ u _) _) _).1 = true
  rw [first_id]
  cases a : List.findSome? _ _ with
  | none =>
    have := List.findSome?_eq_none_iff.1 a _ (mem_halves (ck y (s.key 0 o) 0))
    rw [f] at this; exact absurd ((if_pos (k.trans (congrArg some (one _)))).symm.trans this) (Option.some_ne_none _)
  | some b =>
    obtain ⟨x, -, q⟩ := List.exists_of_findSome?_eq_some a
    rw [f] at q
    split_ifs at q with w
    cases q; exact verdict_of (w.trans (congrArg some (one _).symm))
theorem wound (e : Point s (Unit × Bool) ↪ X) (hm : 1 < s.m) (hw : 1 < s.w) (hg : s.h - s.g = 0) :
    ∃ A : (clocked (oracle e) (mount s X)).Thief,
      (∀ i, Law.Calls Sum.isLeft (A i) (2 ^ s.g + (s.tries + s.c.v * s.c.L + 2 ^ s.g + s.checks) * 256 ^ 16)) ∧
      1 - 2 * (miss s.c ^ s.tries).toReal ≤ (clocked (oracle e) (mount s X)).forges (rom X) A := by
  refine ⟨thief _ fun _ u => seek (oracle e) ((), true) u, thief_calls _ _ fun _ u => seek_calls (oracle e)
    (fun p => Prog.Calls.call_one (R := fun _ => Node) (e p)) ((), true) u, ?_⟩
  refine lower _ _ e (Nat.pos_of_neZero _) (fun x => (fun k => ((((), k.1), k.1), k.2)) <$> keygen (oracle e) x) (by simp)
    (fun G x => let k := keygen (M := Id) G x; let r := sign (M := Id) G k.2 ((), false)
      verdict G k.1 (seek (M := Id) G ((), true) r.2).1 = true ∧ r.1.isSome)
    (fun G x => Stuck G x 0 0 ((), false)) (fun G x => Stuck G x ⟨1, hm⟩ ⟨1, hm⟩ ((), true)) (miss_fin _)
    (fun G x => ?_) (fun G x a b => ?_) (fun _ => stuck ..) fun _ => stuck ..
  · have h := both_call e G
    simp only [bind_map_left]
    refine both_bind e (sim_keygen _ h x) fun k => ?_
    have := (both e G).bind (sim_sign _ h k.2 ((), false)) fun r => (both e G).bind
      (f' := fun a : Sig s × Unit => verdict G k.1 a.1 = true ∧ r.1.isSome) (sim_seek _ h ((), true) r.2) fun a =>
        (both e G).map (fun b => b = true ∧ r.1.isSome) (rel_verify h (((), k.1), k.1) a)
    exact ⟨this.1, by rintro rfl; exact this.2⟩
  · obtain ⟨y, h, rfl⟩ := exists_holds G x
    obtain ⟨l, f⟩ := finRange_two hm
    rw [Stuck, ← row_zero h] at a b
    obtain ⟨d, p⟩ := Option.ne_none_iff_exists'.1 a
    simp only [h.keygen, f, signs h (Nat.pos_of_neZero _), choose, p, Option.elim_some, Option.isSome_some, if_true, later_zero hw,
      Option.map_some]
    exact ⟨seek_wins h hg b rfl (c := ck y (s.key 0 ⟨1, hm⟩) (1 % s.w)) (by simp [conc, ent, Nat.div_eq_of_lt hw]), trivial⟩
end Vrf.Hash.Clock.Runs
namespace Vrf.Hash.Clock
open Common Runs in
theorem needs : Needs := fun X e => by
  obtain ⟨A, c, p⟩ := wound e (by decide) (by decide) rfl
  refine ⟨A, fun i => Law.calls_mono (c i) (by decide), le_trans ?_ p⟩
  have a : (2 : ℝ) ^ (-15.8 : ℝ) ≤ 2 ^ (-15 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have b : (2 : ℝ) ^ (-15 : ℝ) = 1 / 2 ^ 15 := by rw [Real.rpow_neg two_pos.le]; norm_num
  have c : (miss (eights 13).c ^ (eights 13).tries).toReal < _ := miss_13.2
  linarith
end Vrf.Hash.Clock
