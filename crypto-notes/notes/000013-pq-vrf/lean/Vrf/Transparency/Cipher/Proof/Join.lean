import Vrf.Transparency.Cipher.Proof.Tables
import Vrf.Transparency.Cipher.Proof.Once
import Vrf.Vole.Quantum.Proof.Pinned
/-! The errors of the shapes add up. -/
noncomputable section
namespace Vrf.Transparency.Post.Part
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Core Vrf.Qrom Function Ctr
open scoped ENNReal
variable {S W C I G α : Type} {VC : C → Type} {RG : G → Type} {rel : S → W → Prop} (A : I → Part rel VC)

theorem claim_spot {s : S} {x} (h : spot A s = some x) : (A x.1).claim x.2 = s := by
  unfold spot at h; split at h
  · next e => exact Option.some.inj h ▸ e.choose_spec
  · cases h
abbrev Tb := (z : Σ i, (A i).Z) → All (fun i => (A i).V) z
/-- The oracles of the other parts are read from the table `g`. -/
def down (i : I) (g : Tb A) : (z : Σ j, (A j).Z) → Prog _ (A i).V (All (fun j => (A j).V) z)
  | ⟨j, z⟩ => if h : j = i then by subst h; exact call z else pure (g ⟨j, z⟩)
abbrev dn (i : I) (g : Tb A) := onRight (RG := VC) (down A i g)
theorem down_self (i g z) : down A i g ⟨i, z⟩ = call z := dif_pos rfl
theorem down_other {i j} (h : j ≠ i) (g z) : down A i g ⟨j, z⟩ = pure (g ⟨j, z⟩) := dif_neg h
theorem up_self (i g) (p : Prog _ (Two VC (A i).V) α) : (up A i p).via (dn A i g) = p := by
  rw [up, via_via]
  refine (congrArg p.via (funext fun c => ?_)).trans (via_self p)
  rcases c with c | z
  · rfl
  · simp only [via_call, onRight, down_self, own_call]
theorem mix [Fintype I] (i : I) (X : Env C VC) (E : Env G RG) :
    Mix (beside E (env A X)) (pi fun z : Σ j, (A j).Z => (A z.1).law z.2) (beside E ((A i).alone X)) fun g => onRight (dn A i g) := by
  refine Mix.beside (Mix.beside (fun α p φ => ?_) X) E
  rw [mix_mask _ {z | z.1 = i}]
  refine congrArg _ (funext fun g => congrArg (mean · φ) ?_)
  rw [← mix_part (fun z : Σ j, (A j).Z => (A z.1).law z.2) (f := Sigma.mk i) sigma_mk_injective, via_via]
  refine congrArg _ (congrArg p.via (funext fun ⟨j, z⟩ => ?_))
  by_cases h : j = i
  · subst h; simp [down_self]
  · simp [down_other A h, h]; rfl
def off (j : I) (g : Tb A) : (c : C ⊕ (A j).Z) → Prog C VC (Two VC (A j).V c) | .inl c => call c | .inr z => pure (g ⟨j, z⟩)
theorem up_other {i j} (h : j ≠ i) (g) (p : Prog _ (Two VC (A j).V) α) : (up A j p).via (dn A i g) = left (p.via (off A j g)) := by
  rw [up, via_via, left, via_via]
  refine congrArg (Prog.via · p) (funext fun x => ?_)
  rcases x with x | z
  · rfl
  · simp only [via_call, onRight, down_other A h]; rfl
theorem calls_off (j g) {p : Prog _ (Two VC (A j).V) α} {k} (c : Law.Calls Sum.isLeft p k) : Law.Calls Qrom.all (p.via (off A j g)) k :=
  calls_via_one (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr _ => trivial) c

/-! ## Soundness -/
theorem sound [Fintype I] (X : Env C VC) (ε : I → _) (H : ∀ i, Sound (A i).Γ ((A i).alone X) (ε i)) :
    Sound (system A) (env A X) fun q d h => ∑ i, ε i q d h := fun G RG E a B q d h tab cnt => by
  let out (i) (x : S × Σ i, (A i).P) : (A i).St × (A i).P :=
    (((spot A x.1).bind (pick i)).bind fun t => (pick i x.2).map (t, ·)).getD (Classical.arbitrary _)
  let ev (i) : World RG (Ans A) Prop := B >>= fun x => own ((system A).verify x.1 x.2) >>= fun ok =>
    pure ((ok = true ∧ ¬ ∃ w, rel x.1 w) ∧ (spot A x.1).map (·.1) = some i)
  have split : (system A).sound (beside E (env A X)) B ≤ ∑ i, (beside E (env A X)).Pr (ev i) := by
    simp only [System.sound, pr_mean]
    have n (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ind_ne_top _ id
    rw [← ENNReal.toReal_sum fun i _ => n _]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => n _) ?_
    simp only [ev, Env.mean_law, bind_eq, lawWith_bind, Common.mean_bind, ← mean_sum]
    refine mean_mono _ fun s _ => mean_mono _ fun x _ => ?_
    cases e : spot A x.1.1 with
    | none => simp [system, bare, e, lawWith, Prog.via, pure, own]
    | some y =>
      refine mean_mono _ fun r _ => ?_
      simp only [pure, lawWith, mean_pure]
      exact le_trans (by simp) (Finset.single_le_sum (f := fun i => ind (_ ∧ Option.map (·.1) (some y) = some i)) (fun _ _ => zero_le) (Finset.mem_univ y.1))
  refine split.trans (Finset.sum_le_sum fun i _ => (mix A i X E).le fun g => ?_)
  have c := (Vole.counted_via cnt (f := onRight (dn A i g)) (a' := Sum.elim a Qrom.all) (o' := Sum.isRight) (k := 1)
    (fun | .inl _ | .inr (.inl _) => ⟨le_rfl, fun _ => trivial⟩
         | .inr (.inr ⟨j, z⟩) => by
          by_cases h : j = i
          · subst h; simp only [onRight, down_self]; exact ⟨le_rfl, fun _ => trivial⟩
          · simp only [onRight, down_other A h]; trivial)
    fun | .inl _, u | .inr (.inl _), u => ⟨u, le_rfl, fun _ => trivial⟩
        | .inr (.inr ⟨j, z⟩), _ => by
          by_cases h : j = i
          · subst h; simp only [onRight, down_self]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
          · simp only [onRight, down_other A h]; trivial).map (out i)
  rw [one_mul, one_mul] at c
  refine le_trans ?_ (H i G RG E a _ q d h tab c)
  rw [System.sound, bind_map_left]
  simp only [ev, via_bind, own_onRight, via_pure]
  refine Vole.pr_bind_mono _ _ fun ⟨s, j, π⟩ u => ?_
  simp only [bind_eq, lawWith_bind, Common.mean_bind]
  by_cases e : (spot A s).map (·.1) = some i
  · obtain ⟨⟨i', t⟩, e', rfl : i' = i⟩ := Option.map_eq_some_iff.1 e
    clear e; rename' e' => e
    by_cases h : j = i'
    · subst h
      simp only [out, system, bare, e, pick, dif_pos, Option.elim_some, Option.bind_some, Option.map_some, Option.getD_some, up_self]
      exact mean_mono _ fun r _ => by
        simpa [lawWith, pure] using ind_mono fun k => ⟨k.1, fun w h => k.2 _ (claim_spot A e ▸ ((A j).iff t (((A j).turn t).symm w)).1 (by simpa using h))⟩
    · exact (le_of_eq (by simp [system, bare, e, pick, h, lawWith, pure, own, Prog.via])).trans zero_le
  · exact (le_of_eq (by simp [e, lawWith, pure])).trans zero_le
theorem calls_up (i) {p : Prog _ (Two VC (A i).V) α} {k} (c : Law.Calls Qrom.all p k) : Law.Calls Qrom.all (up A i p) k :=
  calls_via_one (fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) c
theorem lawful {np nv ns} (H : ∀ i, Lawful (A i).Γ (A i).T np nv ns) : Lawful (system A) (tester A) np nv ns := by
  refine ⟨fun s π => ?_, fun s w => ?_, fun s π => ?_, fun s u => ?_⟩ <;> simp only [system, bare, tester] <;>
    rcases spot A s with _ | x <;> try trivial
  · rcases e : pick x.1 π with _ | π <;> simp only [Option.elim_some, e]; trivial
    exact Vole.noDraw_via (fun | .inl _ | .inr _ => Vole.noDraw_call _) ((H _).plain ..)
  · exact Vole.lawCalls_map _ (calls_up A _ ((H _).prove ..))
  · rcases e : pick x.1 π with _ | π <;> simp only [Option.elim_some, e]; trivial
    exact calls_up A _ ((H _).verify ..)
  · exact Vole.lawCalls_map _ (calls_up A _ ((H _).simulate ..))
end Vrf.Transparency.Post.Part
