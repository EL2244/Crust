import VrfRefine.Raw.Statement.More
import VrfRefine.Raw.Proof.Lifts
/-! # Losses and finer counts -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Vrf.Core Vrf.Core.Proof Vrf.Qrom
open Common hiding right
open Quantum (Code Attacker Same)
open Vrf.Absorb (absorb)
variable {S Q C α : Type} {B : S → Type} {R : Q → Type} {RC : C → Type}

theorem calls_absorb (O : Env C RC) {m : Q → Bool} {p : Prog _ (Two R RC) α} {n} (h : Law.Calls (onBelow m) p n) :
    Law.Calls m (absorb O p) n := fun s _ => Law.calls_map.2 (calls_serve (fun x t => by
  cases x
  exacts [calls_map_call _ _ le_rfl, fun _ _ => trivial]) h s)
theorem losses : Losses := by
  intro S Q B R b E F m n ε w
  refine ⟨fun C RC O p u => ?_, fun α A f n₀ n₁ l hA hf => ?_⟩
  · rw [Env.Pr, Env.Pr, law_absorb, law_absorb, real_absorb, ideal_absorb]
    refine w _ (calls_absorb O (one_mul n ▸ Hop.calls_via u fun x => ?_))
    rcases x with (x | x) | x | x <;> exact Hop.calls_call _ (by simp)
  · rw [(anyJudge _ _ _ _ b _ A f).1, (anyJudge _ _ _ _ b _ A f).2]
    exact w _ (Hop.calls_le (calls_left.2 hA) (fun a => calls_right.2 (hf a)) l)

theorem reads_of_plain {m : Q → Bool} {p : Prog Q R α} {l n} (h : Law.Plain all p l) (c : Law.Calls m p n) : Reads all m p n := by
  induction p generalizing l n with
  | ret a => trivial
  | draw => exact h
  | ask x k ih => exact ⟨rfl, c.1, fun r => ih r (h.2.2 r) (c.2 r)⟩
theorem marked : Marked := by
  intro S Q B R b I C α RC m' m a c k l
  have cost (s : S) : (if m' s then k else 0) ≤ if m' s then max k 1 else 0 := by split <;> simp
  have one (y : C) : (c y).toNat ≤ if c y then max k 1 else 0 := by cases c y <;> simp
  refine ⟨fun u s t => ?_, fun st => ⟨fun A q d h u => ?_, fun fin ca u j q d h A pl => ?_⟩⟩
  · rcases s with s | y
    · exact (congrArg (Law.Calls _ · _) (backs_inl b s t)).mpr
        (calls_wide (fun _ => rfl) (fun _ => rfl) (Law.calls_mono (u s t) (cost s)))
    · exact calls_map_call _ _ (one y)
  · refine zero_add (max l 1 * h) ▸ (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A (b.beside RC).layer _ _ q d h 0 fun i => ?_).1 _ u fun s t e => ?_
    · show Layer.Mine (b.beside RC).layer _ _ (A.shadow i) b.start 0
      generalize b.start = t
      induction A.shadow i with
      | ret a => trivial
      | draw l k ih => exact fun y _ => ih y
      | ask x k ih =>
        rcases x with x | y
        · exact (if_pos rfl).mpr ih
        · by_cases e : a y
          exacts [(if_pos e).mpr ih, (if_neg e).mpr ⟨show (a y).toNat ≤ 0 by simpa using e, fun r => (Nat.zero_sub _).symm ▸ ih r⟩]
    · rcases s with s | y
      · obtain ⟨f, -, v, e⟩ := st s t
        refine ⟨f.via (wide RC), plain_iff (reads_wide (o := all) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (.of_plain (v.mono (le_max_left ..)) fun _ _ => rfl)), (backs_inl b s t).trans ?_⟩
        rw [e, via_map]; rfl
      · exact ⟨call (R := Two (Two R RC) b.V) (.inl (.inr y)), ⟨e, le_max_right l 1, fun _ => trivial⟩, rfl⟩
  · have (x : S ⊕ C) : Nonempty (Two B RC x) := by cases x <;> infer_instance
    have := layered I I _ _ α α _ _ A (b.beside RC).layer _ _ (Sum.elim all a) (Sum.elim m c) j q d h (max k 1) 0 0 0 pl
      (.inr fun x e => ?_) (fun s t e => ?_) (fun i => own_zero (fun s t e => ?_) _ _) fun _ _ => trivial
    · simpa only [zero_add] using this
    · cases x
      exacts [inferInstance, fin _ e]
    · rcases s with s | y
      · obtain ⟨f, -, v, e⟩ := st s t
        have w := u s t
        rw [e] at w
        refine ⟨f.via (wide RC), reads_wide (o := onBelow m) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((reads_of_plain v (Law.calls_map.1 w)).mono (cost s)), (backs_inl b s t).trans ?_⟩
        rw [e, via_map]; rfl
      · exact ⟨call (R := Two (Two R RC) b.V) (.inl (.inr y)), ⟨e, one y, fun _ => trivial⟩, rfl⟩
    · rcases s with s | y
      · exact absurd rfl e
      · exact calls_map_call _ _ (show (c y).toNat ≤ 0 by simpa using mt (ca y) e)
end VrfRefine.Raw.Proof
