import Vrf.Transparency.Proof.Histories.Game
import Vrf.Transparency.Proof.Histories.Early
/-! # Theorem 3 with the keys extracted before the challenge -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Game Classical Common Vrf.Nizk Vrf.Core Alternating ENNReal
theorem each_asked {G X Y S W Z P K : Type} {RG : G → Type} {V : Z → Type} (pok : X → List (S × P)) :
    ∀ (n : ℕ) (x : Fin n → X) (N : Asked X W Y), Leaves (fun r => N ⊆ r.2 ∧ ∀ i, ∃ ρ, (x i, ρ, r.1 i) ∈ r.2)
      ((each n fun i => call (R := Two (Two RG fun _ : X => Y) V) (.inl (.inr (x i)))).serve (early (K := K) pok) N)
  | 0, _, _ => ⟨List.Subset.refl _, fun i => i.elim0⟩
  | n + 1, x, N => by
    simp only [each, serve_seq, serve_call]
    refine Hop.leaves_bind (P := fun r => ∃ ρ, r.2 = (x 0, ρ, r.1) :: N)
      (Hop.leaves_bind (Hop.leaves_true _) fun ρ _ _ => ⟨ρ, rfl⟩) fun r ⟨ρ, e⟩ => ?_
    refine Hop.leaves_bind (each_asked pok n (fun i => x i.succ) r.2) fun v ⟨s, h⟩ => ⟨fun _ m => s (e ▸ .tail _ m), fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact ⟨ρ, s (e ▸ .head _)⟩
    | succ i => exact h i
variable {X Key S F Sh C Sd A P O Br : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {c : Cipher Key F Sh} {H : Hash X S F C Sd}
  [Fintype F] [Fintype Sd] [Nonempty Sd] {know : A → P × P}
theorem under_le {links : ℕ} {εs : ℝ} (h0 : 0 ≤ εs) (hs : c.Sums links εs) (x : Closing S F C A) (ws : List (Key × Key)) :
    mean (unif ((Fin 4 → F) × Sd)) (fun v => ind (size x ≤ links ∧ ∃ w w', ws = [w, w'] ∧ Under c H w.1 w'.1 x v.1)) ≤ .ofReal εs := by
  by_cases q : size x ≤ links ∧ ∃ w w', ws = [w, w'] ∧ (oddLinks c H w.1 w'.1 x).Nonempty
  · obtain ⟨sz, w, w', rfl, ne⟩ := q
    rw [mean_unif_prod]
    refine (mean_mono _ (g' := fun γ => ind (∑ l ∈ oddLinks c H w.1 w'.1 x, c.G γ l = 0)) fun γ _ => mean_le _ fun _ _ =>
      ind_mono fun ⟨_, _, _, e, r⟩ => by cases e; exact r.2).trans ?_
    rw [mean_ind]
    exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) h0).2 (hs _ ne ((card_oddLinks ..).trans sz))
  · exact (mean_le _ fun _ _ => (ind_neg fun ⟨a, w, w', e, r⟩ => q ⟨a, w, w', e, r.1⟩).le).trans zero_le
theorem bound {f : O → Fork X Key S F Sh C A P n} {win suspects} {holds : Br → Prop}
    (h : ∀ o (w : Proved c S) ks γ, w.keys ⊆ ks → win o w.shown γ → H.Passes w.shown (f o).g γ (f o).top ∧
      ((∀ i : Fin n, ∃ k k', Has c H ks ((f o).g i.castSucc).pk k ∧ Has c H ks ((f o).g i.succ).pk k' ∧
        ¬ Under c H k k' ((f o).closing i) (γ i).1) → ∃ b ∈ suspects o ks, holds b)) : Bound c H know f win suspects holds := by
  intro K Z G V R Γ E ν εs links q' B hq
  have hq' := challenged_calls (j := 1) f hq fun _ => Bool.toNat_le _
  rw [mul_one] at hq'
  refine ⟨fun h0 hv e0 hs => ?_, early_costs _ (fun _ => le_rfl) (fun _ => rfl) hq'
    (fun _ h => by simpa using challenged_calls (j := 0) f h fun _ => le_rfl)
    (fun _ h => Hop.leaves_bind h fun _ l => Hop.leaves_map _ fun _ => l)
    fun _ _ h => by simpa using challenged_calls (j := 1) f h fun _ => Bool.toNat_le _⟩
  refine (wins_early _ E h0 hv e0 (under_le (H := H) e0 hs) (fun _ => rfl) hq'
    (seen := fun r x γ => ∃ i, (f r.1).closing i = x ∧ r.2 i = γ) ?_ fun r w ks e sub ⟨sm, kn, wn⟩ g => ?_).trans_eq (by push_cast; rfl)
  · simp only [challenged, serve_seq, serve_map]
    refine Hop.leaves_bind (Hop.leaves_true _) fun o _ => leaves_map_iff.2 (leaves_mono (each_asked _ n _ _) fun v h => ?_)
    rintro _ _ ⟨i, rfl, rfl⟩; exact h.2 i
  have mono {l : List (Key × Key)} (s : l ⊆ ks) : keys l ⊆ keys ks := fun _ m =>
    let ⟨a, b, d⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨a, s b, d⟩
  obtain ⟨p, h⟩ := h r.1 w (keys ks) r.2 (keys_eq w ▸ mono sub) ((show Proved.shown c w = _ from e) ▸ wn)
  refine h fun i => ?_
  obtain ⟨v, e1, e2, nb⟩ := g _ _ ⟨i, rfl, rfl⟩ (kn i)
  obtain _ | ⟨⟨⟨s, k⟩, r1⟩, _ | ⟨⟨⟨s', k'⟩, r2⟩, _ | _⟩⟩ := v <;> simp only [pok, List.map, List.cons.injEq, reduceCtorEq, and_false] at e1
  obtain ⟨rfl, rfl, -⟩ := e1
  exact ⟨k.1, k'.1, ⟨mono e2 (by simp [keys]), r1.1⟩, ⟨mono e2 (by simp [keys]), r2.1⟩, fun u =>
    nb ⟨(size_closing (p.closed i).2.2.count).trans_le (sm _), k, k', rfl, u⟩⟩
theorem theorem3_known_proof : Theorem3Known := by
  intro X Key S F Sh C Sd A P _ _ _ _ _ c H know n ⟨_, h2⟩
  exact bound fun o w ks γ sub ⟨p, na⟩ => ⟨p.1, fun g => by_contra fun no => na (Fork.agrees h2 p sub (fun b m h => no ⟨b, m, h⟩) g)⟩
theorem rooted_theorem3_known_proof : Rooted.Theorem3Known := by
  intro X Key S F Sh C Sd A P N _ _ _ _ _ c H T know n ⟨_, h2⟩ ap
  refine bound fun o w ks γ sub ⟨p, na⟩ => ⟨p.1, fun g => by_contra fun no => na ?_⟩
  obtain ⟨p, nb, h⟩ := Rooted.reduce ap p fun b m h => no ⟨b, m, h⟩
  exact h (Fork.agrees h2 p sub nb g)
end Vrf.Transparency.Anchored
