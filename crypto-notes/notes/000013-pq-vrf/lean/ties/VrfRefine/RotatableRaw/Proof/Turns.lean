import VrfRefine.RotatableRaw.Statement
import VrfRefine.Rotatable.Proof.Numbers
import VrfRefine.Rotatable.Proof.Games.General
import VrfRefine.Raw.Proof.Lifts
import VrfRefine.Raw.Proof.Cells
import VrfRefine.Raw.Proof.Tables
import Vrf.Transparency.Proof.BytesText
import Vrf.Math.Streams.Rare
import Vrf.Math.Ideal.Proof.Beside
/-! # The bridge from strings to the points of the model -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical Vrf.Transparency.Bytes Rotatable Rotatable.Play Vrf.Core Vrf.Core.Proof Vrf.Vole
open Common hiding right
open Vrf.Nizk (record Log)
variable {cap L : ℕ} {α β : Type}

theorem cut_eq (v : Block L) : cut cap v = .ofNat _ (number (.ofFn v)) := Fin.ext <| eq_of_bit fun i => by
  simp only [cut, Fin.val_ofNat, bit_mod, bit_number]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getD_eq_getElem?_getD]
  · rfl
theorem cut_law (h : cap ≤ 8 * L) : (unif (Block L)).map (cut cap) = unif (Fin (2 ^ cap)) := by
  let e (v : Block L) : Fin (2 ^ (8 * L)) := ⟨number (.ofFn v), by simpa using number_lt (.ofFn v)⟩
  have b : e.Bijective := (Fintype.bijective_iff_injective_and_card e).2 ⟨fun a b u =>
    List.ofFn_injective (number_inj (by simp) (congrArg Fin.val u)), by simp [pow_mul]⟩
  have := congrArg (PMF.map (Fin.ofNat (2 ^ cap))) (Vrf.Streams.unif_mod (N := 2 ^ (8 * L)) (c := 2 ^ (8 * L - cap)) (K := 2 ^ cap)
    (by rw [← pow_add, Nat.sub_add_cancel h]))
  rw [← unif_map_equiv (.ofBijective e b), PMF.map_comp, PMF.map_comp, PMF.map_comp] at this
  refine .trans (congrArg (PMF.map · _) (funext fun v => Fin.ext ?_)) (this.trans ?_)
  · simp [cut_eq, e]
  · rw [show Fin.ofNat (2 ^ cap) ∘ Fin.val = id from funext fun v => Fin.ext (Nat.mod_eq_of_lt v.2), PMF.map_id]
variable (cap L) in
abbrev cells : Raw.Cells (fun _ : Bytes ⊕ Bytes => Block L) (Ans cap) := Raw.single (fun _ => True) Pt.text fun _ => cut cap
theorem sound (h : cap ≤ 8 * L) : (cells cap L).Sound (fun _ => unif _) (law cap) 1 ∧ ∀ G rest, (cells cap L).table G rest = table cap G :=
  have := Raw.Proof.singles _ _ (fun _ : Bytes ⊕ Bytes => Block L) (Ans cap) (fun _ => True) Pt.text (fun _ => cut cap) (fun _ => unif _)
    (law cap) (fun _ _ _ _ e => text_injective e) fun _ _ => cut_law h
  ⟨this.1, fun G rest => funext fun x => (this.2 G rest x).trans (if_pos trivial)⟩
/-- The chance at G of a program on strings and points has the model's chance as its mean. -/
theorem mean_of (h : cap ≤ 8 * L) (p : Prog _ (Two (fun _ : Bytes ⊕ Bytes => Block L) (Ans cap)) Prop) {f : Oracle L → ℝ}
    (e : ∀ G, f G = (Env.fixed (table cap G)).Pr (Raw.freeze G p)) :
    Raw.Mean (fun _ => unif _) f ((Env.random (law cap)).Pr (((cells cap L).bridge fun _ => unif _).ideal p)) :=
  (Raw.Proof.plain (sound h).1 p f).1 fun G rest => by dsimp only; rw [(sound h).2, e]

theorem fixed_seen (G : Oracle L) (g) (A : Caller L α) : fixed g (seen cap G A) = fixed G A := by
  induction A with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask s k ih =>
    refine (fixed_bind g _ _).trans ?_
    dsimp only; split <;> exact (PMF.pure_bind ..).trans (ih _)
theorem seen_calls (G : Oracle L) {A : Caller L α} {q} (c : Law.Calls (fun _ => true) A q) : Asks (seen cap G A) q :=
  Vrf.Nizk.calls_via_one (fun s => by split; exacts [Law.calls_map.2 (Hop.calls_one _), trivial]) c
theorem freeze_right (G : Oracle L) (p : Run cap α) : Raw.freeze G (right p) = p := by
  simp only [Raw.freeze, right, via_via, via_call, via_self]
theorem freeze_bind (G : Oracle L) (p : Prog _ (Two _ (Ans cap)) α) (k : α → Prog _ _ β) :
    Raw.freeze G (p >>= k) = Raw.freeze G p >>= fun a => Raw.freeze G (k a) := via_bind ..
theorem turns : Turns := fun cap L h α A => by
  refine ⟨fun G g => fixed_seen G g A, fun q c => ⟨?_, fun G => seen_calls G c⟩, fun w => ?_⟩
  · obtain ⟨-, -, -, -, -, cost⟩ := Raw.Proof.reads _ _ _ _ _ _ _ _ (sound h).1
    exact one_mul q ▸ (Raw.Proof.lifts _ _ _ _ _ Unit α).1 _ _ 1 (fun _ => A) q (cost (fun _ => true) (fun _ => true) (by simp)) (fun _ => c) ()
  · rw [turned, (Raw.Proof.anyJudge _ _ _ _ _ _ (fun _ => A) w).2]
    refine mean_of h _ fun G => ?_
    simp only [Env.Pr, Env.law_fixed, freeze_bind, freeze_right, fixed_bind, fixed_seen]
    rw [Raw.freeze, left, via_via, fixed_via _ (by simp [NoDraw, pure])]
    simp
theorem turned_map (f : α → β) (A : Caller L α) : turned cap (f <$> A) = f <$> turned cap A := by
  simp only [turned, Raw.Proof.layer_run, aside, serve_map, Functor.map_map]
theorem turned_leaves {P : α → Prop} {A : Caller L α} (h : Leaves P A) : Leaves P (turned cap A) := by
  simp only [turned, Raw.Proof.layer_run, aside, Vrf.Nizk.leaves_map_iff]
  exact Vrf.Nizk.leaves_served (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_served h _ _)) _ _

/-! ## A watcher of the run on G -/
/-- A call with its note in the log. -/
def note (z : Pt) (l : Log (Ans cap)) : Run cap (Ans cap z × Log (Ans cap)) := (fun v => (v, ⟨z, v⟩ :: l)) <$> call z
theorem fixed_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {k k' : (x : Q) → σ → Prog Z V (R x × σ)}
    (e : ∀ x s, fixed g (k x s) = fixed g (k' x s)) (p : Prog Q R α) (s : σ) : fixed g (p.serve k s) = fixed g (p.serve k' s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind g _ _).trans ((congrArg₂ PMF.bind (e x s) (funext fun r => ih ..)).trans (fixed_bind g _ _).symm)
/-- **What follows from the logged run of A on G** has a mean, and any bound for the logged runs in the model. -/
theorem watched (h : cap ≤ 8 * L) (A : Caller L α) (w : α × Log (Ans cap) → Run cap Prop) {ε : ℝ} {q : ℕ} {P : α → Prop}
    (c : Law.Calls (fun _ => true) A q) (l : Leaves P A)
    (b : ∀ B : Run cap α, Asks B q → Leaves P B → (Env.random (law cap)).Pr (record B [] >>= w) ≤ ε) :
    Below (fun G => (Env.fixed (table cap G)).Pr (record (seen cap G A) [] >>= w)) ε := by
  let K := cells cap L
  let ask := call (R := Two (fun _ : Bytes ⊕ Bytes => Block L) (Ans cap))
  let host (s) (t : Log (Ans cap)) := if h : ∃ z : Pt, z.text = s then right (note h.choose t) >>= fun r => (·, r.2) <$> ask (.inl s)
    else (·, t) <$> ask (.inl s)
  refine ⟨_, ?_, mean_of h (A.serve host [] >>= fun r => right (w r)) fun G => ?_⟩
  · rw [Env.Pr, Raw.Proof.ideal_cells, law_aside, law_swap, ← law_inline]
    refine Raw.Proof.pr_le' (Raw.Proof.tabled_random _) fun o => ?_
    let k (s) : Run cap (Block L) := (Raw.Proof.typedHost K (.inl s)).via (Raw.Proof.pin o)
    have one (s) : (∃ h : ∃ z : Pt, z.text = s, ∃ f, k s = f <$> call h.choose) ∨ (¬ ∃ z : Pt, z.text = s) ∧ ∃ v, k s = pure v := by
      simp only [k, Raw.Proof.typedHost]
      split
      · next m =>
        have e : m.choose.1.text = s := (List.mem_singleton.1 m.choose_spec).symm
        have e' := text_injective ((Exists.choose_spec (p := fun z : Pt => z.text = s) ⟨_, e⟩).trans e.symm)
        refine .inl ⟨⟨_, e⟩, fun v => Raw.pick s default (o (.inl (m.choose, [⟨_, v⟩]))), ?_⟩
        rw [e']; rfl
      · next m => exact .inr ⟨fun ⟨z, e⟩ => m ⟨⟨z, trivial⟩, List.mem_singleton.2 e.symm⟩, _, rfl⟩
    refine le_trans (le_of_eq ?_) (b (A.via k) (Vrf.Nizk.calls_via_one (fun s => ?_) c) (Vrf.Nizk.leaves_via l _))
    · rw [Env.Pr, law_inline, ← law_swap, Raw.Proof.law_pin, via_via]
      refine pr_eq (Raw.Proof.tabled_random _) fun g => congrFun (congrArg _ ?_) _
      simp only [via_bind, via_serve, right, via_via, via_call, record, serve_via, fixed_bind]
      refine congrArg₂ _ (fixed_serve g (fun s t => ?_) ..) (funext fun r => congrArg _ (via_self _))
      rcases one s with ⟨u, f, e⟩ | ⟨u, v, e⟩
      · simp only [host, dif_pos u, via_bind, via_map, ask, via_call, note, right]
        change fixed g (_ >>= fun a => _ <$> k s) = _
        rw [e]; rfl
      · dsimp only [host]
        rw [dif_neg u, via_map, via_call]
        change fixed g (_ <$> k s) = _
        rw [e]; rfl
    · rcases one s with ⟨u, f, e⟩ | ⟨u, v, e⟩ <;> rw [e]
      exacts [Law.calls_map.2 (Hop.calls_one _), trivial]
  · simp only [freeze_bind, freeze_right]
    rw [Raw.freeze, via_serve, record, seen, serve_via]
    congr 3; funext s t
    simp only [host]
    split <;> rfl
end VrfRefine.RotatableRaw
