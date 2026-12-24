import Vrf.Ring.Quantum.Proof.Unique
/-! # Part 2 -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Vrf.Vole (val val_bind val_pure val_map val_via val_call val_ite val_ask val_ret noDraw_bind noDraw_map noDraw_via noDraw_ite fixed_eq_val)
open Quantum (Tabled)
open scoped ENNReal
section
variable {Q Q' V N B α β : Type} {R : Q → Type} {R' : Q' → Type} (κ : PMF B)
theorem run_bind (A : Talks R V N B α) (f : α → Prog Q R β) :
    Talks.run κ (A >>= fun a => up (f a)) = A.run κ >>= fun r => (·, r.2) <$> f r.1 := by
  rw [Talks.run, serve_seq]; congr 1; funext r
  rw [up, serve_via]; exact (serve_still (fun x => call x) _ _).trans (by rw [via_self])
theorem run_via (A : Talks R V N B α) (f : (c : Q ⊕ List V × N) → Talks R' V N B (Two R (fun _ => B) c)) (r : (x : Q) → Prog Q' R' (R x))
    (e : ∀ x, f (.inl x) = up (r x)) (e' : ∀ m, f (.inr m) = .ask (.inr m) .ret) : Talks.run κ (A.via f) = (A.run κ).via r := by
  rw [Talks.run, Talks.run, serve_via, via_serve]; congr 1; funext c s
  rcases c with x | m
  · rw [e, up, serve_via]; exact ((serve_still (fun x => call x) _ _).trans (by rw [via_self])).trans (by simp only [coining, via_map, via_call])
  · rw [e']; exact (serve_call (h := coining κ) (.inr m) s).trans (by simp only [coining, via_map, via_sample])
end
section
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} (L : S.Listed)
/-- The point of the two tables that answers H′. -/
def spot (S : Scheme W K X M V) (ω : W.Ω) (a : X × V) : X × V ⊕ V × X := (S.holder ω a).elim (.inl a) fun pk => .inr (pk, a.1)
theorem holder_spec {ω a pk} (h : S.holder ω a = some pk) : ∃ k ∈ S.chosen ω pk, (S.F k (some a.1)).val ω = a.2 := by
  rw [Scheme.holder] at h; split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
theorem spot_injective (ω) : Injective (spot S ω) := fun a a' e => by
  unfold spot at e
  cases h : S.holder ω a <;> cases h' : S.holder ω a' <;> simp only [h, h', Option.elim, reduceCtorEq] at e
  · exact Sum.inl.inj e
  obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (Sum.inr.inj e)
  obtain ⟨k, c, v⟩ := holder_spec h; obtain ⟨k', c', v'⟩ := holder_spec h'
  obtain rfl := Option.some.inj (c.symm.trans c')
  exact Prod.ext e (by rw [← v, ← v', show a.1 = a'.1 from e])
def route (ω : W.Ω) : (c : (W.Z ⊕ S.Z) ⊕ X × V) → Prog _ (Two (S.Side Y) fun _ : V × X => Y) (S.Hashes Y c)
  | .inl (.inl z) => .ret (W.g ω z)
  | .inl (.inr z) => .ask (.inl (.inl z)) .ret
  | .inr a => (S.holder ω a).elim (.ask (.inl (.inr a)) .ret) fun pk => .ask (.inr (pk, a.1)) .ret
theorem route_plain (ω c) : NoDraw (route (S := S) (Y := Y) ω c) := by
  rcases c with (z | z) | a
  exacts [trivial, fun _ => trivial, by rw [route]; cases S.holder ω a <;> exact fun _ => trivial]
def readAt : (c : X × V ⊕ V × X) → Two (fun _ => Y) (fun _ => Y) c → Y | .inl _, y => y | .inr _, y => y
variable [Fintype Y] [Nonempty Y] {E₀ : Env S.Z S.RZ}
theorem route_law (tb : Tabled E₀ all) (ω) (p : Prog _ (S.Hashes Y) α) : (side E₀).law (p.via (drop ω)) =
    (Core.beside (side E₀) (.random fun _ : V × X => unif Y)).law (p.via (route ω)) := by
  rw [Math.law_beside, side, outerHash, Math.law_beside, Math.law_beside]
  refine Normal.mix_eq tb fun g => ?_
  let ν : (c : X × V ⊕ V × X) → PMF (Two (fun _ => Y) (fun _ => Y) c) := fun | .inl _ => unif Y | .inr _ => unif Y
  rw [Math.fixed_aside, Math.fixed_aside, law_fill _ g (aside _ _), ← Math.law_beside, ← law_assoc, ← law_fill,
    besides _ _ _ _ _ _ _ ν _ (fun _ => rfl) fun _ => rfl,
    ← Normal.random_rename (ν' := ν) (e := spot S ω) _ (fun a => readAt _) (spot_injective ω) fun a => by cases spot S ω a <;> exact PMF.map_id _]
  simp only [via_via]; congr 2; funext c
  rcases c with (z | z) | a
  · rfl
  · rfl
  · change (readAt (spot S ω a) <$> call (spot S ω a)).bind .ret = _
    rw [route, spot]; cases S.holder ω a <;> rfl
variable [Fintype K] [Nonempty K]
omit [Fintype Y] [Nonempty Y] in
theorem _root_.Vrf.Ring.Scheme.Listed.outputs_val (G) (l : List (L.vrf Y).Claim) : val G (L.outputs l) =
    l.filterMap fun c => (val G ((L.vrf Y).check c)).map (⟨c.1, c.2.1, ·⟩) := by
  simp only [Listed.outputs, val_map, val_forEach, List.filterMap_map]; rfl
omit [Fintype Y] [Nonempty Y] in
theorem _root_.Vrf.Ring.Scheme.Listed.outputs_plain (pl : S.Plain) (l : List (L.vrf Y).Claim) : NoDraw (L.outputs l) :=
  noDraw_map _ (plain_forEach _ fun c => noDraw_map _ (L.check_plain pl c))
end
theorem fair_fixed {G X V Y : Type} {RG : G → Type} (g : Table (Two RG fun _ : V × X => Y)) (l : List (Output X V Y)) :
    fixed g (Core.anyOf l fun o => Not <$> o.fair) = .pure (∃ o ∈ l, ¬ ∃ pk ∈ o.keys, (g (.inr (pk, o.x)) : Y) = o.y) :=
  Math.fixed_anyOf g _ _ l fun o _ => by
    rw [Math.fixed_map, Output.fair, Math.fixed_anyOf g _ (fun pk => (g (.inr (pk, o.x)) : Y) = o.y) _ fun _ _ => rfl, PMF.pure_map]
theorem qUnbiased : QUnbiased := by
  intro W K X M V Y N B _ _ _ _ ⟨S, L, E₀, rd, pl, tb⟩ u₀ β Φ A
  let last (r : List (Output X V Y) × Said V N B) : Prog _ (Two (S.Side Y) fun _ : V × X => Y) Prop := do
    let bad ← Core.anyOf r.1 fun o => Not <$> o.fair
    pure (¬ bad ∧ Φ r.2 r.1)
  have tr : qtrial (side E₀) β Φ (L.player A) = ((W.μ.bind fun ω => (Core.beside (side E₀) (.random fun _ : V × X => unif Y)).law
      (((L.judged A).run β).via (route ω) >>= last)) True).toReal := by
    rw [← Env.law_sample_seq]
    refine congrArg (Env.Pr _) (congrArg (Prog.draw _) (funext fun ω => congrArg (· >>= last) (run_via β _ _ _ (fun c => ?_) fun _ => rfl)))
    rcases c with (z | z) | a
    exacts [rfl, rfl, by rw [asPlayer, route]; cases S.holder ω a <;> rfl]
  simp only [Listed.reaches]
  rw [tr, lies_eq, Listed.pairsOf, twin_eq]
  refine master E₀ (Normal.tabled_beside (side_tabled E₀ tb) _) route route_plain (route_law tb) fun ω g => ?_
  intro G
  have hG : Holds ω G := rfl
  simp only [Listed.judged, run_bind, Math.fixed_seq, Math.fixed_via g _ G fun c => fixed_eq_val g (route_plain ω c), bind_map_left,
    Math.fixed_map, ← mean_ind_true, mean_bind, mean_map, ← mean_add, fixed_eq_val G (L.outputs_plain pl _), mean_pure, last,
    fair_fixed, Math.fixed_pure]
  refine mean_mono _ fun r _ => ?_
  rw [← mean_bind, ← Math.fixed_seq]
  refine split L pl hG u₀ r.1 _ fun a b w => ⟨?_, w⟩
  rintro ⟨o, ho, no⟩
  rw [L.outputs_val] at ho
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 ho
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k, m, rfl, m₀, u, hu, ux, uv⟩ := L.keyed hG rd a hc hy
  refine no ⟨_, m, ?_⟩
  have ch := chosen_of b (List.mem_append_left _ m₀)
  have ex : ∃ pk, ∃ k' ∈ S.chosen ω pk, (S.F k' (some c.2.1)).val ω = (S.F k (some c.2.1)).val ω := ⟨_, k, ch, rfl⟩
  have hd : S.holder ω (c.2.1, (S.F k (some c.2.1)).val ω) = some ((S.F k none).val ω) := by
    rw [Scheme.holder, dif_pos ex]
    obtain ⟨k', c', v'⟩ := ex.choose_spec
    obtain rfl : k' = k := by_contra fun ne => b ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩), _, _, ne,
      by rw [ux, uv]; exact v', by rw [ux, uv]⟩
    exact congrArg some ((anyLabeller S.F).fits ω [] none _ _ c').symm
  simp only [G, route, hd]; rfl
end Vrf.Ring.Owned
