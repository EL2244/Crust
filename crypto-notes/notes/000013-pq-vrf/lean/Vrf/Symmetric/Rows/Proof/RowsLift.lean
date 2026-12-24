import Vrf.Symmetric.Rows.Statement.QuantumServed
import Vrf.Symmetric.Rows.Proof.QuantumNamed
/-! # The reductions on rows lift -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
theorem rowsLift : RowsLift := by
  intro G RG _ _ t R Γ C d c z co y₀ o r w hx ho ⟨_, hr, hw⟩
  let E : Env G RG := .random fun g => .pure (Classical.arbitrary _)
  have hE : Quantum.Tabled E all := Quantum.Lifting.tabled_random ..
  have f (sa : Salting R.St z.Sent z.Salt) (H : (R.form Γ C d c z co sa).X.Chain C.rel) (dg : H.D → z.D) (n₀ : H.counters = z.counters) :=
    let L := R.form Γ C d c z co sa
    hashedForms _ _ _ _ _ _ _ _ _ _ (leanFaker Γ z H dg n₀ sa co) (L.tells H _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  let L := R.lean Γ C d c z co 0
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have rd (pk) : Law.Calls (Sum.elim o fun _ => false) ((R.frame (Pt.Ans (R := C.rel) (X := L.X))).read pk) r :=
    Nizk.calls_via_one (fun _ => by exact Hop.calls_call _ le_rfl) (hr pk)
  have cl (pk a x y) : Law.Calls o ((R.frame (Pt.Ans (R := C.rel) (X := L.X))).claim pk a x y) w :=
    Hop.calls_add (p := R.point _ _) (m := 0) (hw ..) fun _ => trivial
  refine ⟨fun sa H dg n₀ => ⟨(f sa H dg n₀).1, fun Y μ A q l h n ct s pk => ?_⟩, fun hc => ⟨(f ..).2.1 hc, fun k hk => ?_⟩⟩
  · obtain ⟨s', v⟩ := holderLifts _ _ _ _ _ E Pt.law (f sa H dg n₀).1 hE Y μ A n s
    have u := tellerLifts _ _ _ _ _ E Pt.law (f sa H dg n₀).1 hE _ 1 q l h n s'
    exact ⟨u.1 pk, u.2.1 (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k)) pk,
      u.2.2 o r w (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
        rd cl (fun _ _ => trivial) pk⟩
  let N := R.named Γ C d c z co y₀
  have u : N.Ok Pt.law k := by
    refine ⟨hashedSubjects_law, fun _ _ => plain_of (Frame.noDraw_swap ..) (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hk ..) fun _ => trivial)),
      fun _ σ s w e => ?_⟩
    exact .of_eq (renamings.1 L _ _ (.fixed (S := L.S) L.R ((), fun _ _ => ())) (.fixed (S := L.S) L.R ((), fun _ _ => ())) Stmt.name
      (Faker.naming (S := L.S) L.faker Stmt.name) co.once 0 σ s w rfl rfl rfl rfl e)
  refine ⟨u, fun w1 μ A q l h n ct s pk => ?_⟩
  have ok : (R.whole Γ C d c z co y₀).Ok := (f ..).2.1 hc
  obtain ⟨s', v⟩ := holder_counts N.Γ _ _ N.prove μ A n s
  obtain ⟨s₂, v₂⟩ := ((namedValues _ _ _ _ _ E Pt.law ok hE N k (.pure pk) (.pure y₀) u).2 _).2 n s'
  have a := (v₂ 1 q l h).1 (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
  have b := (v₂ 1 q l h).2 o r (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k)) rd
    fun _ _ => Law.calls_mono (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hw ..) fun _ => trivial)) w1
  have t₁ := tellerLifts _ _ _ _ _ E Pt.law ok hE _ 1 q l h n s₂
  have t₂ := (tellerLifts _ _ _ _ _ E Pt.law ok hE _ 1 q l (r + h) n s₂).2.2 o r w b rd cl (fun _ _ => trivial) pk
  exact ⟨t₁.1 pk, t₁.2.1 a pk, (show r + (1 + w) * n + (r + h) = 2 * r + (1 + w) * n + h by omega) ▸ t₂⟩
end Vrf.Symmetric.Rows
