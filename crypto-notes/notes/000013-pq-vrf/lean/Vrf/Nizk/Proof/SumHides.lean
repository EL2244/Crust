import Vrf.Nizk.Proof.Sum
import Vrf.Nizk.Proof.Rom
/-! # Systems side by side: zero knowledge up to a right guess -/
noncomputable section
namespace Vrf.Nizk.Parts
open Classical Common Function Vrf.Nizk.System
variable {I G α : Type} {RG : G → Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) {q n : ℕ} (J : Finset I)
/-- The parts in `J` are simulated, and the others are real. -/
def mix : (c : Ask G (Σ i, Z i) (Σ i, S i) (Σ i, W i)) → St Γ → World RG (All V) (c.Reply RG (All V) (Σ i, P i) × St Γ)
  | .other g, u => (·, u) <$> call (Sum.inl g)
  | .hash z, u => (fun v => (v, u.1, u.2.1, ⟨z, v⟩ :: u.2.2)) <$> own ((part V z.1).up ((Γ z.1).patched (u.2.1 z.1) z.2))
  | .prove s w, u => if (System.pi Γ).Admits u.1 s w then if s.1 ∈ J then
      (fun r => (r.1.map (Sigma.mk s.1), (s, w) :: u.1, update u.2.1 s.1 r.2, u.2.2)) <$>
        own ((part V s.1).up ((Γ s.1).simulate s.2 (u.2.1 s.1)))
      else (·, (s, w) :: u.1, u.2) <$> own ((System.pi Γ).prove s w) else pure (none, u)
theorem pair_eq {i : I} {x : (Σ i, S i) × Σ i, W i} {y} : pair i x = some y ↔ x = (⟨i, y.1⟩, ⟨i, y.2⟩) := by
  simp only [pair, Option.bind_eq_some_iff, Option.map_eq_some_iff, pick_eq]
  exact ⟨fun ⟨_, a, _, b, c⟩ => c ▸ Prod.ext a b, fun e => ⟨y.1, e ▸ rfl, y.2, e ▸ rfl, rfl⟩⟩
theorem admits {L i} {s : S i} {w : W i} (h : (System.pi Γ).Admits L ⟨i, s⟩ ⟨i, w⟩) : (Γ i).Admits (L.filterMap (pair i)) s w := by
  obtain ⟨⟨w', a, b⟩, c⟩ := h
  obtain rfl : w = w' := by simpa using a
  refine ⟨b, fun o y m e => ?_⟩
  obtain ⟨x, hx, p⟩ := List.mem_filterMap.1 m
  obtain rfl := pair_eq.1 p
  have := c ⟨i, o⟩ _ hx ⟨y.1, pick_self .., e⟩
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Prod.ext this.1 this.2
theorem pi_patched (u : (i : I) → (Γ i).σ) (j : I) (z : Z j) :
    (System.pi Γ).patched u ⟨j, z⟩ = (part V j).up ((Γ j).patched (u j) z) := by
  show Option.elim ((Γ j).set (u j) z) _ _ = (part V j).up (Option.elim _ _ _)
  cases (Γ j).set (u j) z <;> rfl
theorem others_fits' {G S W Z P : Type} {RG : G → Type} {V : Z → Type} (p : Prog G RG α) :
    Asker.Fits (p.via fun g => call (Ask.other g) : Asker RG V S W P α) q n :=
  Asker.Fits.mono ⟨calls_via_zero (fun g => (Asker.Fits.other g).1) p, calls_via_zero (fun g => (Asker.Fits.other g).2) p⟩ zero_le zero_le
theorem asks_fits (i : I) {B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) α} (h : B.Fits q n) (u) :
    Asker.Fits (B.serve (asks Γ J i) u) q n := h.serve (fun c u => by
    rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩ <;> simp only [asks]
    · exact (Asker.Fits.other _).map _
    · refine Asker.Fits.map ?_ _; split
      · subst_vars; exact .hash _
      · exact others_fits' _
    · split
      · cases pick j w
        · exact .pure _
        · simp only [Option.elim]; split
          · subst_vars; exact (Asker.Fits.prove _ _).map _
          · split <;> exact (others_fits' _).map _
      · exact .pure _) u
theorem pi_simulate (j : I) (s : S j) (u) : (System.pi Γ).simulate ⟨j, s⟩ u =
    (fun r => (r.1.map (Sigma.mk j), update u j r.2)) <$> (part V j).up ((Γ j).simulate s (u j)) := rfl
variable {J}
theorem mix_keeps {i : I} (hi : i ∉ J) (c) (u : St Γ) (h : u.2.1 i = (Γ i).start) :
    Leaves (fun r => r.2.2.1 i = (Γ i).start) (mix (RG := RG) Γ J c u) := by
  rcases c with g | z | ⟨⟨j, s⟩, w⟩ <;> simp only [mix]
  · exact Hop.leaves_map _ fun _ => h
  · exact Hop.leaves_map _ fun _ => h
  · split
    · split
      · rename_i a
        exact Hop.leaves_map _ fun _ => (update_of_ne (fun e : i = j => hi (e ▸ a)) ..).trans h
      · exact Hop.leaves_map _ fun _ => h
    · exact h
theorem asks_real {i : I} (hi : i ∉ J) (h0 : ∀ z, (Γ i).set (Γ i).start z = none)
    (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) α) :
    ((Γ i).real (B.serve (asks Γ J i) (first Γ))).via (part V i).down = B.serve (mix Γ J) (first Γ) := by
  have := serve_abs_inv (fun u : St Γ => (u, u.1.filterMap (pair i))) (h := mix (RG := RG) Γ J)
    (h' := fun c u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (asks Γ J i c u.1).serve (Γ i).realHost u.2).via (part V i).down)
    (mix_keeps Γ hi) (fun c u h => ?_) B (s := first Γ) rfl
  · rw [← via_serve] at this
    rw [real, serve_serve_pair]
    simpa [first] using (congrArg ((fun r => (r.1, r.2.1)) <$> ·) this).symm
  have left {β : Type} {j} (h : j ≠ i) (p : Prog (Z j) (V j) β) (t) : (((away (RG := RG) h p).via fun g => call (Ask.other g)).serve
      (Γ i).realHost t).via (part V i).down = (·, t) <$> own ((part V j).up p) := by
    rw [serve_left (fun g s => serve_call _ _ _), via_map, away_down]
  rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩ <;> simp only [mix, asks]
  · rfl
  · split
    · subst_vars; rw [h, (Γ j).patched_unset h0]; rfl
    · rename_i e; simp [left e]
  · by_cases a : (System.pi Γ).Admits u.1 ⟨j, s⟩ w
    · obtain ⟨w', m, -⟩ := a.1
      obtain rfl := pick_eq.1 m
      simp only [if_pos a, pick_self, Option.elim]
      by_cases e : j = i
      · subst e; simp [hi, realHost, admits Γ a, pi_prove, Into.own_down, pair]
      · by_cases m : j ∈ J <;> simp [e, m, left e, pi_prove, pair, pick_ne e]
    · simp [a]
def split (i : I) (u : St Γ) : St Γ × List (S i × W i) × (Γ i).σ × Log (V i) :=
  ((u.1, update u.2.1 i (Γ i).start, u.2.2), u.1.filterMap (pair i), u.2.1 i, (part V i).log u.2.2)
theorem asks_sim (i : I) (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) α) :
    ((B.serve (asks Γ J i) (first Γ)).serve (Γ i).simHost ([], (Γ i).start, [])).via (part V i).down =
      (fun r => ((r.1, (split Γ i r.2).1), (split Γ i r.2).2)) <$> B.serve (mix Γ (insert i J)) (first Γ) := by
  have := serve_abs (split Γ i) (h := mix (RG := RG) Γ (insert i J))
    (h' := fun c u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (asks Γ J i c u.1).serve (Γ i).simHost u.2).via (part V i).down)
    (fun c u => ?_) B (first Γ)
  · rw [← via_serve, show split Γ i (first Γ) = (first Γ, [], (Γ i).start, []) by simp [split, first, Into.log]] at this
    rw [serve_serve_pair]
    simpa using (congrArg ((fun r => ((r.1, r.2.1), r.2.2)) <$> ·) this).symm
  have left {β : Type} {j} (h : j ≠ i) (p : Prog (Z j) (V j) β) (t) : (((away (RG := RG) h p).via fun g => call (Ask.other g)).serve
      (Γ i).simHost t).via (part V i).down = (·, t) <$> own ((part V j).up p) := by
    rw [serve_left (fun g s => serve_call _ _ _), via_map, away_down]
  rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩ <;> simp only [mix, asks, split]
  · rfl
  · split
    · subst_vars; simp [simHost, Into.own_down, log_self]
    · rename_i e; simp [left e, update_of_ne e, log_ne e]
  · by_cases a : (System.pi Γ).Admits u.1 ⟨j, s⟩ w
    · obtain ⟨w', m, -⟩ := a.1
      obtain rfl := pick_eq.1 m
      simp only [if_pos a, pick_self, Option.elim]
      by_cases e : j = i
      · subst e; simp [simHost, admits Γ a, Into.own_down, pair]
      · by_cases m : j ∈ J <;>
          simp [e, m, left e, pi_prove, pair, pick_ne e, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
    · simp [a]
theorem win_split {i : I} (hi : i ∉ J) (r : Prop × St Γ) (h : win Γ J (r.1, (split Γ i r.2).1) ∨ (Γ i).Hit (split Γ i r.2).2) :
    win Γ (insert i J) r := by
  rcases h with (h | ⟨x, hx, m, ⟨⟨j, z⟩, v⟩, hz, g⟩) | ⟨y, hy, z, hz, g⟩
  · exact .inl h
  · refine .inr ⟨x, hx, Finset.mem_insert_of_mem m, _, hz, ?_⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 g
    have : j ≠ i := fun a => hi (a ▸ ((congrArg (fun x : (Σ i, S i) × Σ i, K i => x.1.1) e).symm ▸ m :))
    exact List.mem_map.2 ⟨y, by simpa [split, update_of_ne this] using hy, e⟩
  · obtain ⟨x, hx, p⟩ := List.mem_filterMap.1 hy
    obtain rfl := pair_eq.1 p
    obtain ⟨⟨⟨j, z'⟩, v⟩, ha, p⟩ := List.mem_filterMap.1 hz
    refine .inr ⟨_, hx, Finset.mem_insert_self .., _, ha, ?_⟩
    by_cases e : j = i
    · subst e
      have := log_self (V := V) j z' v []
      simp only [Into.log, List.filterMap_cons, p, List.filterMap_nil, List.cons.injEq, and_true] at this
      exact List.mem_map.2 ⟨_, this ▸ g, rfl⟩
    · have := log_ne (V := V) e z' v []
      simp [Into.log, p] at this
variable {ν : (i : I) → (z : Z i) → PMF (V i z)}
theorem mix_empty (h0 : ∀ i z, (Γ i).set (Γ i).start z = none) (E : Env (G ⊕ Σ i, Z i) (Two RG (All V)))
    (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) Prop) :
    E.Pr ((System.pi Γ).real B) ≤ E.Pr (win Γ ∅ <$> B.serve (mix Γ ∅) (first Γ)) := by
  have := serve_abs_inv Prod.fst (h := mix (RG := RG) Γ ∅) (h' := (System.pi Γ).realHost)
    (Inv := fun u => ∀ i, u.2.1 i = (Γ i).start) (fun c u a => ?_) (fun c u a => ?_) B (s := first Γ) fun _ => rfl
  · rw [real]
    exact (congrArg (fun p => Env.Pr _ (Prod.fst <$> p)) this.symm).trans_le
      (by rw [Functor.map_map]; exact Env.pr_mono_map _ _ fun _ _ => .inl)
  · rcases c with g | z | ⟨s, w⟩ <;> simp only [mix, Finset.notMem_empty, if_false]
    · exact Hop.leaves_map _ fun _ => a
    · exact Hop.leaves_map _ fun _ => a
    · split
      · exact Hop.leaves_map _ fun _ => a
      · exact a
  · rcases c with g | ⟨j, z⟩ | ⟨s, w⟩ <;> simp only [mix, realHost, Finset.notMem_empty, if_false]
    · rfl
    · rw [a, (Γ j).patched_unset (h0 j)]; rfl
    · split <;> simp
theorem mix_step {i : I} (hi : i ∉ J) (h0 : ∀ z, (Γ i).set (Γ i).start z = none) (E : Env G RG)
    (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) Prop) :
    (rom E fun z : Σ i, Z i => ν z.1 z.2).Pr (win Γ J <$> B.serve (mix Γ J) (first Γ)) ≤
      (rom E fun z : Σ i, Z i => ν z.1 z.2).Pr (win Γ (insert i J) <$> B.serve (mix Γ (insert i J)) (first Γ)) +
        (Γ i).slack (env E ν i) (win Γ J <$> B.serve (asks Γ J i) (first Γ)) := by
  have d := (part V i).pr_down E (ν := ν i) (ν' := fun z => ν z.1 z.2) fun _ => PMF.map_id _
  rw [slack_eq, ← d, ← d, real_map, via_map, asks_real Γ hi h0, serve_map, via_map, via_map, asks_sim, Functor.map_map,
    Functor.map_map]
  have b := Env.pr_mono_map (rom E fun z : Σ i, Z i => ν z.1 z.2) (B.serve (mix Γ (insert i J)) (first Γ))
    fun r _ => win_split Γ hi r
  linarith
theorem mix_le [Fintype I] [LinearOrder I] (h0 : ∀ i z, (Γ i).set (Γ i).start z = none) (E : Env G RG)
    (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) Prop) (J : Finset I) (low : ∀ i ∈ J, ∀ j < i, j ∈ J) :
    (rom E fun z : Σ i, Z i => ν z.1 z.2).Pr ((System.pi Γ).real B) ≤
      (rom E fun z : Σ i, Z i => ν z.1 z.2).Pr (win Γ J <$> B.serve (mix Γ J) (first Γ)) + ∑ i ∈ J, (Γ i).slack (env E ν i) (asker Γ i B) := by
  let : DecidableEq I := fun a b => propDecidable (a = b)
  induction J using Finset.induction_on_max with
  | empty => simpa using mix_empty Γ h0 _ B
  | insert i J hi ih =>
    have n : i ∉ J := fun m => lt_irrefl _ (hi i m)
    have e : Finset.univ.filter (· < i) = J := Finset.ext fun j => by
      simpa using ⟨fun l => (Finset.mem_insert.1 (low i (Finset.mem_insert_self ..) j l)).resolve_left l.ne, hi j⟩
    have a := ih fun j m k l => (Finset.mem_insert.1 (low j (Finset.mem_insert_of_mem m) k l)).resolve_left (l.trans (hi j m)).ne
    have b := mix_step Γ (ν := ν) n (h0 i) E B
    rw [Finset.sum_insert n, asker]; simp only [e]; linarith
end Vrf.Nizk.Parts
namespace Vrf.Nizk
open Classical Common
variable {I G : Type} [Fintype I] {RG : G → Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) {ν : (i : I) → (z : Z i) → PMF (V i z)}
theorem System.pi_slack [LinearOrder I] (h0 : ∀ i z, (Γ i).set (Γ i).start z = none) (E : Env G RG)
    (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) Prop) :
    (System.pi Γ).slack (rom E fun z => ν z.1 z.2) B ≤ ∑ i, (Γ i).slack (Parts.env E ν i) (Parts.asker Γ i B) := by
  have := Parts.mix_le Γ (ν := ν) h0 E B Finset.univ fun _ _ _ _ => Finset.mem_univ _
  have e : Parts.mix (RG := RG) Γ Finset.univ = (System.pi Γ).simHost := funext fun c => funext fun u => by
    rcases c with g | ⟨j, z⟩ | ⟨⟨j, s⟩, w⟩
    · rfl
    · exact congrArg (_ <$> own ·) (Parts.pi_patched Γ u.2.1 j z).symm
    · simp only [Parts.mix, System.simHost, Finset.mem_univ, if_true]
      refine congrArg (ite _ · _) (Eq.symm ?_)
      exact (congrArg _ (own_map ..)).trans (Functor.map_map ..)
  have e' : Parts.win Γ Finset.univ = fun r => r.1 ∨ (System.pi Γ).Hit r.2 := funext fun r => by simp [Parts.win, System.Hit]
  rw [e, e'] at this
  rw [System.slack_eq]; exact sub_le_iff_le_add'.2 this
theorem System.Hides.pi {ε : I → ℕ → ℕ → ℝ} (h0 : ∀ i z, (Γ i).set (Γ i).start z = none) (h : ∀ i, (Γ i).Hides (ν i) (ε i)) :
    (System.pi Γ).Hides (fun z => ν z.1 z.2) fun q n => ∑ i, ε i q n := fun _ _ E B q n f =>
  let : LinearOrder I := .lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  (System.pi_slack Γ h0 E B).trans (Finset.sum_le_sum fun i _ => h i _ _ _ _ q n ((Parts.asks_fits Γ _ i f _).map _))
end Vrf.Nizk
