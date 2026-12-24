import Vrf.Qrom.Proof.Normal.Late
import Vrf.Qrom.Proof.Normal.Runs
import Vrf.Qrom.Statement.OneShot
/-! # Keys of a second kind: honest keys stay pseudorandom, and forks are forgeries -/
noncomputable section
namespace Vrf.Qrom.OneShot
open Classical Vrf.Core Function Vrf.Math Vrf.Qrom.Normal
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Y : Type} {R : Q → Type} (S : Scheme Q R) (Γ : Signature Q R S.Out) (μ : PMF Y) (U : S.Users)

theorem noForks : NoForks := fun Q Y R S Γ μ E A c hE => by
  rw [Verifier.forks, Verifier.forks, Signature.twice, pr_holding, pr_holding]
  refine pr_le_of (tabled_beside hE _) fun g => ?_
  simp only [fixed_seq, ← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ⟨⟨k, x, p⟩, p'⟩ _ => ?_
  rcases k with k | k <;> rcases p with p | p <;> rcases p' with p' | p' <;>
    simp only [first, second, fixed_seq, fixed_outer, fixed_left, fixed_map, mean_bind, mean_map, fixed_pure, mean_pure, Option.elim,
      Option.map_none, ne_eq, not_true, false_and, and_false, ind_false, mean_const, zero_le]
  · refine le_add_right (mean_mono _ fun v _ => mean_mono _ fun w _ => ind_mono fun ⟨a, b, c⟩ => ⟨?_, ?_, ?_⟩) <;> rintro rfl <;> simp_all
  · refine le_add_left (mean_mono _ fun v _ => mean_mono _ fun w _ => ind_mono fun ⟨a, b, d⟩ => ?_)
    cases v <;> cases w <;> first | exact ⟨fun e => d (by simp [e]), rfl, rfl⟩ | simp at a b

/-- Points of H′ under keys of the first kind, and of the second. -/
def parted : Point (wide S Γ).toVerifier → Point S.toVerifier ⊕ (Γ.VK × S.In) × S.Out
  | ((.inl pk, x), v) => .inl ((pk, x), v)
  | ((.inr vk, x), v) => .inr ((vk, x), v)
theorem nest_via {C G G' G'' α β γ σ τ : Type} {RC : C → Type} {RG : G → Type} {RG' : G' → Type} {RG'' : G'' → Type} (p : Prog C RC α)
    (h : (x : C) → σ → Prog G RG (RC x × σ)) (l : α × σ → Prog G RG β) (H : (x : G) → τ → Prog G' RG' (RG x × τ))
    (J : (x : G') → Prog G'' RG'' (RG' x)) (f : β × τ → Prog G'' RG'' γ) (s u) : ((p.serve h s >>= l).serve H u).via J >>= f =
      p.serve (fun x s => (Law.nest h H x s).via J) (s, u) >>= fun r => ((l (r.1, r.2.1)).serve H r.2.2).via J >>= f := by
  rw [← via_serve, ← bind_pure ((p.serve h s >>= l).serve H u), serve_nest]; simp only [via_bind, bind_pure, LawfulMonad.bind_assoc]
theorem narrow_same (real : Bool) (A) : (aside (fun _ => μ) (((((wide S Γ).hashed Y).system U).test (fun _ => μ) real).run A ())).Same
    (aside (fun _ => μ) ((((S.hashed Y).system U).test (fun _ => μ) real).run ((narrow S Γ Y μ U).run A) ())) := by
  refine .trans (.of_alike (Quantum.aside_new (V := fun _ => Y) (fun _ => μ) (V' := Two (fun _ => Y) fun _ => Y) (ν' := Quantum.both (fun _ => μ) fun _ => μ) (e := parted S Γ)
    (m := fun | ((.inl _, _), _) => id | ((.inr _, _), _) => id) ?_ ?_ _).symm) (.trans ?_ (.of_eq (congrArg _
      (run_aside (V := fun _ : (Γ.VK × S.In) × S.Out => Y) _ _ _ _).symm)))
  · rintro ⟨⟨a | a, x⟩, v⟩ ⟨⟨b | b, y⟩, w⟩ e <;> simp_all [parted]
  · rintro ⟨⟨a | a, x⟩, v⟩ <;> exact PMF.map_id _
  refine .trans (Quantum.Same.aside _ ?_) (Prog.Same.of_alike (Quantum.aside_joint ..)).symm
  rw [thru_eq, thru_eq]
  simp only [Code.run, System.test, via_bind, via_serve, bind_map_left, left, via_map, via_each, via_via, via_call, each_map,
    Quantum.toNew, Quantum.toJoint, via_pure]
  refine Prog.Same.right _ fun k => .trans ?_ (.of_eq (nest_via ..).symm)
  refine serve_same (σ := (((wide S Γ).hashed Y).system U).State × (((wide S Γ).hashed Y).system U).Drawn)
    (τ := Unit × ((S.hashed Y).system U).State × ((S.hashed Y).system U).Drawn)
    (fun s u => ∃ l, s = ((fun i => .inl (u.2.1.1 i), u.2.1.2.1, l), u.2.2) ∧ System.acts l = System.acts u.2.1.2.2 ∧
      ∀ e r, ⟨.output e, r⟩ ∈ l ↔ ⟨.output e, r⟩ ∈ u.2.1.2.2) ?_ ?_ _ ⟨_, rfl, rfl, by simp⟩
  · rintro a _ ⟨_, ⟨pk, s, l'⟩, D⟩ ⟨l, rfl, h, h'⟩
    refine .of_eq (congrArg pure (congrArg (a ∧ ·) (propext (forall₂_congr fun e _ => and_congr ?_ (by simp only [h'])))))
    exact h ▸ Iff.rfl
  rintro c _ ⟨_, ⟨pk, s, l'⟩, D⟩ ⟨l, rfl, h, h'⟩ F G H
  rcases c with (x | ⟨⟨pk' | vk, x⟩, v⟩) | (e | (⟨i, x, a⟩ | i) | p) | e
  all_goals dsimp +instances only [Law.nest, narrow, System.tested, System.host, outer]
  all_goals try simp only [left, right, via_bind, via_map, via_call, via_via, via_pure, serve_map, serve_call, Quantum.Borrow.past, Quantum.toNew,
    Quantum.toJoint, bind_map_left, System.tested, System.host, outer, parted, id_map, pure_bind, LawfulMonad.bind_assoc, Sum.elim_inl, map_pure]
  iterate 3 exact Prog.Same.right _ fun r => H _ _ _ ⟨l, rfl, h, h'⟩
  · refine Prog.Same.right _ fun r => ?_
    cases r <;> simp only [Option.elim_none, Option.elim_some, via_pure, via_map, via_call, pure_bind, bind_map_left, id_map]
    exacts [H _ _ _ ⟨_, rfl, h, by simp [h']⟩, Prog.Same.right _ fun r => H _ _ _ ⟨_, rfl, h, by simp [h']⟩]
  · refine Prog.Same.right _ fun r => H _ _ _ ⟨_, rfl, ?_, by simp [h']⟩
    exact congrArg₂ (fun b l => (UserAct.prove i x a, b || U.asked) :: l) Option.isSome_map h
  · exact H _ _ _ ⟨_, rfl, congrArg _ h, by simp [h']⟩
  · exact p.elim
  · refine Prog.Same.right _ fun r => ?_
    cases r <;> cases real <;> cases D.2 e <;> simp only [Option.elim_none, Option.elim_some, via_pure, via_map, via_call, via_sample, pure_bind,
      bind_map_left, id_map, Quantum.toNew, Quantum.toJoint, parted, or_true, true_or, if_true, Bool.false_eq_true, reduceCtorEq, or_false,
      if_false, map_pure] <;> repeat first | exact H _ _ _ ⟨l, rfl, h, h'⟩ | refine Prog.Same.right _ fun r => ?_
theorem honest : Honest := fun Q Y R S Γ μ E U => by
  refine ⟨fun A => ?_, ?_⟩
  · simp only [System.pseudorandom, world, beside_pr, (narrow_same S Γ μ U _ A).pr E]
  · rintro ((x | ⟨⟨pk | vk, x⟩, v⟩) | c) s hc
    exacts [⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, nomatch hc]
end Vrf.Qrom.OneShot
