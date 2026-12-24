import Vrf.Transparency.Statement.Joined
import Vrf.Nizk.Proof.SumHides
import Vrf.Nizk.Proof.Comap
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk
variable {S W : Type} (rel : S → W → Prop)
theorem idle_lawful (t np nv ns : ℕ) : (Piece.idle rel).Γ.Lawful t np nv ns :=
  ⟨fun _ => rfl, nofun, fun _ => nofun, fun _ _ => Nat.zero_le _, fun _ _ => trivial, fun _ => nofun, fun _ _ => trivial⟩
theorem idle_hides : (Piece.idle rel).Γ.Hides (Piece.idle rel).law fun _ _ => 0 := fun G RG E B q n _ => by
  let g : (c : Ask G Empty S W) → World RG (fun _ : Empty => Unit) (c.Reply RG (fun _ => Unit) Empty) :=
    fun | .other g => call (Sum.inl g) | .hash z => z.elim | .prove .. => pure none
  have a : (Piece.idle rel).Γ.real B = B.via g := serve_fst (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c L _ => by
    rcases c with g | z | ⟨s, w⟩
    · simp [System.realHost]; rfl
    · exact z.elim
    · simp only [System.realHost]; split <;> rfl) B trivial
  have b : Prod.fst <$> B.serve (Piece.idle rel).Γ.simHost ([], (Piece.idle rel).Γ.start, []) = B.via g :=
    serve_fst (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c L _ => by
      rcases c with g | z | ⟨s, w⟩
      · simp [System.simHost]; rfl
      · exact z.elim
      · simp only [System.simHost]; split <;> rfl) B trivial
  rw [System.slack_eq, a, ← b]
  exact sub_nonpos.2 (Env.pr_mono_map _ _ fun _ _ => .inl)
theorem idle_extracts : (Piece.idle rel).Γ.Extracts (Piece.idle rel).law fun _ _ _ => 0 := fun G α RG E X q n m _ =>
  (pr_zero _ (leaves_map_iff.2 ((Piece.idle rel).Γ.leaves_ideal true (Inv := fun t => ¬ t.failed) (fun c t r k h => by
    rcases c with g | z | s | ⟨s, π⟩ | _
    · exact k ▸ h
    · exact z.elim
    · exact k.2.2.2 ▸ h
    · exact π.elim
    · exact k ▸ h) X id))).le
theorem joins : Joins := fun S W I _ rel A => by
  refine ⟨fun h ⟨o, n⟩ => by cases o; exacts [n, h _ n], fun t np nv ns l => ?_⟩
  have l' : ∀ o, (orIdle A o).Γ.Lawful t np nv ns := fun o => by cases o; exacts [idle_lawful .., l _]
  refine ⟨(System.Lawful.pi _ l').comap .., fun ε h => ?_, fun ε h G α RG E q n m X f g => ?_⟩
  · have := System.Hides.pi (fun o => (orIdle A o).Γ) (ν := fun o => (orIdle A o).law) (ε := fun o => o.elim (fun _ _ => 0) ε) (fun o => (l' o).start)
      fun o => by cases o; exacts [idle_hides rel, (h _).2]
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add] at this
    refine fun G RG E B q n c => ((toParts A).slack_le _ id _ _ (fun s w _ => ?_) B).trans
      (this G RG E _ q n ((toParts A).asker_fits _ c))
    have e : ∀ o, (orIdle A o).Γ.secret = id := fun o => by cases o; exacts [rfl, (h _).1]
    show (turnAt A s).symm ((orIdle A _).Γ.secret (turnAt A s w)) = w
    rw [e]; exact Equiv.symm_apply_apply ..
  · have := System.Extracts.pi (fun o => (orIdle A o).Γ) (ν := fun o => (orIdle A o).law) (ε := fun o => o.elim (fun _ _ _ => 0) ε)
      (fun o => by cases o; exacts [idle_extracts rel, h _]) E ((toParts A).trier_fits (fun s k => (turnAt A s).symm k.2) f)
      (calls_via_one (fun c => by
        cases c <;> first | exact Law.calls_map.2 (Hop.calls_call _ le_rfl) | exact Hop.calls_call _ le_rfl) g)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add] at this
    exact ((toParts A).simExt_eq ..).trans_le this
theorem joinsComplete : JoinsComplete := fun S W I _ rel A ε h G RG E q B c l ⟨s, w⟩ => by
  let Γ : (o : Option I) → System (fun s w => o.isSome ∧ (orIdle A o).r s w) (orIdle A o).V (orIdle A o).P W :=
    fun o => { (orIdle A o).Γ with }
  have : ∀ o, Nonempty ((orIdle A o).St × W) := fun o => by
    cases o; exacts [⟨s, w⟩, (h _).1.elim fun t => ⟨t, w⟩]
  have := System.Complete.pi Γ (ν := fun o => (orIdle A o).law) (ε := fun o => o.elim (fun _ => 0) ε) (fun o G RG E B q c => by
    cases o with
    | none => exact (pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => by
        simp [leaves_pure])).le
    | some i => simp only [System.incomplete, Option.isSome_some, true_and]; exact (h i).2 G RG E B q c)
    G RG E ((toParts A).both <$> B) q (Law.calls_map.2 c)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add] at this
  refine le_trans (le_of_eq ?_) this
  simp only [System.incomplete, bind_map_left]
  refine congrArg _ (bind_congr_leaves l fun x ⟨i, t, e⟩ => congrArg _ (funext fun ok => congrArg (pure <| · ∧ _) (propext ?_)))
  have p : (place A x.1).1.isSome := by rw [place, dif_pos ⟨⟨i, t⟩, e⟩]; rfl
  refine ⟨fun r => let ⟨v, a, b⟩ := (toParts A).rel_wit _ _ r; ⟨v, a, p, b⟩, fun ⟨v, a, _, b⟩ => ?_⟩
  exact (congrArg _ ((turnAt A x.1).symm_apply_apply x.2)).mp ((toParts A).rel_fro x.1 _ ⟨v, a, b⟩)
end Vrf.Transparency
