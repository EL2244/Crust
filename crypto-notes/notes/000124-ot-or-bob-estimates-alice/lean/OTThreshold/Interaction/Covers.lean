import OTThreshold.Background.Sources

/-! # Smaller views stay smaller

`S.Covers S'` says that `S'` has the same outputs as `S`, with views that tell no more. Every way of building sources from
sources preserves this. -/

noncomputable section
namespace OTThreshold.Source.Covers

variable {X Y X' Y' T : Type} {S S' S'' : Source X Y}

/-- The usual case: the views of `S'` are those of `S`, put in another order. -/
theorem of_views (φ : S.ViewA → S'.ViewA) (ψ : S.ViewB → S'.ViewB) (views : S'.views = S.views.map fun v => (φ v.1, ψ v.2))
    (alice : ∀ v, S'.outA (φ v) = S.outA v := by exact fun _ => rfl)
    (bob : ∀ v, S'.outB (ψ v) = S.outB v := by exact fun _ => rfl) : S.Covers S' :=
  ⟨φ, ψ, views, fun v _ => ⟨alice v.1, bob v.2⟩⟩

theorem trans (h : S.Covers S') (h' : S'.Covers S'') : S.Covers S'' := by
  obtain ⟨φ, ψ, views, same⟩ := h
  obtain ⟨φ', ψ', views', same'⟩ := h'
  refine ⟨fun v => φ' (φ v), fun v => ψ' (ψ v), by rw [views', views, Law.map_map], fun v hv => ?_⟩
  obtain ⟨alice, bob⟩ := same' (φ v.1, ψ v.2) (views ▸ Law.mem_support_map.2 ⟨v, hv, rfl⟩)
  exact ⟨alice.trans (same v hv).1, bob.trans (same v hv).2⟩

theorem map (h : S.Covers S') (f : X → X') (g : Y → Y') : (S.map f g).Covers (S'.map f g) :=
  let ⟨φ, ψ, views, same⟩ := h
  ⟨φ, ψ, views, fun v hv => ⟨congrArg f (same v hv).1, congrArg g (same v hv).2⟩⟩

theorem talk (h : S.Covers S') (τ : X → Y → T) : (S.talk τ).Covers (S'.talk τ) := by
  obtain ⟨φ, ψ, views, same⟩ := h
  refine ⟨fun v => (φ v.1, v.2), fun v => (ψ v.1, v.2), ?_, fun _ hw => ?_⟩
  · simp only [views, Law.map_map]
    exact S.views.map_congr_support fun v hv => by rw [(same v hv).1, (same v hv).2]
  · obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hw
    simpa using same v hv

theorem prod {U U' : Source X' Y'} (h : S.Covers S') (h' : U.Covers U') : (S.prod U).Covers (S'.prod U') := by
  obtain ⟨φ, ψ, views, same⟩ := h
  obtain ⟨φ', ψ', views', same'⟩ := h'
  refine ⟨fun v => (φ v.1, φ' v.2), fun v => (ψ v.1, ψ' v.2), ?_, fun _ hw => ?_⟩
  · simp only [views, views', Law.map_prod_map, Law.map_map]
  · obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hw
    obtain ⟨first, second⟩ := Law.mem_support_prod.1 hv
    simp [same _ first, same' _ second]

theorem pi {ι : Type} [Finite ι] {S S' : ι → Source X Y} (h : ∀ i, (S i).Covers (S' i)) : (pi S).Covers (pi S') := by
  choose φ ψ views same using h
  refine ⟨fun v i => φ i (v i), fun v i => ψ i (v i), ?_, fun _ hw => ?_⟩
  · simp only [views, Law.pi_map, Law.map_map]
  · obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hw
    simp [fun i => same i _ (Law.mem_support_pi.1 hv i)]

end OTThreshold.Source.Covers
