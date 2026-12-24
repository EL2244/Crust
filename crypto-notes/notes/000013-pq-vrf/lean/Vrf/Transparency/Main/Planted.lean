import Vrf.Transparency.Proof.Gate
import Vrf.Transparency.Proof.Planter
import Vrf.Transparency.Main.Privacy
import Vrf.Transparency.Main.Counts
import Vrf.Transparency.Main.Fresh
/-! # Privacy with planted labels -/
namespace Vrf.Transparency
open Common Fintype
theorem fresh_planted : Alternating.FreshPlanted := Alternating.freshPlanted

theorem calls_eq {Q α : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) (e : ∀ x, o x = o' x) :
    Law.Calls o' p n := funext e ▸ h
theorem planting_alternating : Alternating.Planting := by
  intro X Z Key S F P K V N _ _ _ _ _ _ _ E Γ read cut ν εzk g np nv ns q n h m A game D h1 law hid hr hcut fit
  have early b two test (t : Fin N) : Early (D b two test t) [] :=
    teller_early two t _ Γ _ _ _ (Post := fun _ _ => True) (.map (gated_keeps two t cut b A))
  have pass b two test (t : Fin N) := passes _ _ _ _ _ _ _ _ _ _ _ N _ Γ read cut b two test t g np nv ns q n 2 h m (A.gated True)
    (fun r => r.1 ∧ (two → r.2 = some t)) law hcut (fit b).1
    (fun j => by simp [Alternating.labelling, Law.Calls, call, sample, Prog.bind_eq, Prog.bind, Prog.pure_eq])
    (calls_eq (fit b).2.1 <| by rintro (((_ | _) | _) | _ | _ | _ | _) <;> rfl)
    (calls_eq (fit b).2.2 <| by rintro (((_ | _) | _) | _ | _ | _ | _) <;> rfl)
  have count b two test (t : Fin N) := (counts _ _ _ _ _ _ _ _ _ _ _ _ N (Alternating.labelling E) _ Γ read Says.pubs two test t g np nv ns q n
    ((fun r => r.1 ∧ (two → r.2 = some t)) <$> game b) law ⟨Law.calls_map.2 (fit b).1.1, Law.calls_map.2 (fit b).1.2⟩).2.2.1 m
    (Law.calls_map.2 (calls_eq (fit b).2.2 <| by rintro (((_ | _) | _) | _ | _ | _ | _) <;> rfl))
  have main := privacy _ _ _ _ _ _ _ _ _ _ _ N _ Γ read cut (.random Alternating.keyLaw) (Alternating.own X F) ν εzk _ g np nv ns q n
    (A.gated True) h1 law hid hr hcut (Alternating.stray E) fun b => (fit b).1
  rw [← Alternating.sown] at main
  change ∀ b two test t, Law.Calls _ (D b two test t) _ ∧ Law.Calls _ (D b two test t) _ at pass
  change ∀ b two test t, Law.Calls _ (D b two test t) _ at count
  change _ ≤ _ + ∑ b, ∑ two, ∑ test, ∑ t : Fin N, |Labelling.fresh _ _ t (D b two test t)| at main
  clear_value D
  have one b two test (t : Fin N) := fresh_planted X Z Key S F V E ν t m (D b two test t)
  refine ⟨main.trans ?_, fun b two test t => ⟨early b two test t, (one b two test t).2.1, (one b two test t).2.2 _
    (calls_eq (calls_mono (pass b two test t).2 (by omega)) <| by rintro (_ | _ | _) <;> rfl)⟩⟩
  have near b two test (t : Fin N) : |(Alternating.labelling E).fresh (Alternating.sown ν) t (D b two test t)| ≤
      ((h + 2 * N) / card S + m ^ 2 / card F) + |planted (Alternating.sown ν) E (Alternating.planter t m (D b two test t))| := by
    have := (one b two test t).1 _ (early b two test t) (calls_eq (pass b two test t).1 <| by rintro (((_ | _) | _) | _ | _) <;> rfl)
      (calls_eq (count b two test t) <| by rintro (((_ | _) | _) | _ | _) <;> rfl)
    push_cast at this
    exact sub_le_iff_le_add.1 (((abs_sub_abs_le_abs_sub ..).trans this).trans_eq (by ring))
  rw [add_assoc (_ + _)]
  refine add_le_add_right ((Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun two _ => Finset.sum_le_sum fun test _ =>
    Finset.sum_le_sum fun t _ => near b two test t).trans_eq ?_) _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_bool, card_fin, nsmul_eq_mul]
  push_cast; ring

theorem planting_block : Block.Planting := by
  intro Z Key S B P K V N _ _ _ _ _ _ _ E r₀ r₁ ne L
  refine ⟨fun a k y o n₀ n₁ => ⟨⟨(E k).symm y - a.β, fun e => n₀ ?_, fun e => n₁ ?_⟩, by simp [L, Block.labelling, blockLabel,
    Block.Padding.all]⟩, ?_⟩
  · rw [← o.1, show (Block.Padding.all ne).r₀ = _ from e.symm]; simp
  · rw [← o.2, show (Block.Padding.all ne).r₁ = _ from e.symm]; simp
  intro Γ read cut H ν εzk g np nv ns q n A W h1 law hid hr hcut fit
  have f := fresh_block _ Z Key S B V E (.all ne) H ν
  have := privacy _ _ _ _ _ _ _ _ _ _ _ N L Γ read cut H (fun x => .pure ((Block.Padding.all ne).pad x)) ν εzk _ g np nv ns q n A
    h1 law hid hr hcut f.1 fit
  rw [← Block.world] at this
  simpa only [L, fun j D => (f.2 j D).1] using this
end Vrf.Transparency
