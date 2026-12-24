import Vrf.Ring.Proof.HonestCounts
import Vrf.Ring.Proof.HonestBeside
import Vrf.Nizk.Proof.Basic
/-! # The calls of the reductions for correctness and for many proofs -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {U : ℕ} {o : W.Z → Bool}
  {f i w r p t np nv ns a h v n m : ℕ} [Fintype Y] [Nonempty Y] {A : S.Crowd U Y}
theorem fresher_calls {c : S.Ask U → Bool} {k : ℕ} {pk} (e : (A pk).Calls (Sum.elim c fun _ => false) k)
    (short : Leaves (·.length ≤ m) (A pk)) (hr : ∀ g, (S.T.root g).prog.Calls (fun z => c (.world z)) r) :
    (S.fresher A pk).Calls c (k + m * r) := by
  refine calls_aside _ (calls_bind_upto (calls_serve (fun c l => ?_) e _) (Ring.leaves_serve short _ _) fun y hy =>
    (calls_forEach (fun u _ => (calls_up' (calls_base (calls_up' (hr _)))).map) hy).map)
  rcases c with (z | z | ⟨j, x⟩ | ⟨j, root, p, x, m⟩) | a <;> exact (Prog.Calls.call _).map
theorem fresher_fits (hr : ∀ g, (S.T.root g).prog.Calls o r) (fit : A.Fits o a h v n m) : (S.fresher A).Fits o (a + m * r) h v n :=
  ⟨fun pk => fresher_calls (fit.world pk) (fit.short pk) hr,
    fun pk => fresher_calls (r := 0) (fit.hash pk) (fit.short pk) fun _ => .none _ _,
    fun pk => fresher_calls (r := 0) (fit.value pk) (fit.short pk) fun _ => .none _ _,
    fun pk => fresher_calls (r := 0) (fit.prove pk) (fit.short pk) fun _ => .none _ _⟩
theorem fresher_short {pk} (short : Leaves (·.length ≤ m) (A pk)) : Leaves (·.length ≤ m) (S.fresher A pk) :=
  leaves_map (Ring.leaves_serve (P := (·.length ≤ m)) (leaves_bind (Ring.leaves_serve short _ _) fun y hy => leaves_map (leaves_forEach ..) fun _ e =>
    (List.length_filter_le ..).trans (e.trans_le hy)) _ _) fun _ h => h
theorem crowded_calls (l : S.Γ.Lawful t np nv ns) {c : S.Ask U → Bool} {k ch : ℕ} {pk} (e : (S.fresher A pk).Calls c k)
    (short : Leaves (·.length ≤ m) (A pk)) (hi : ∀ s, (S.inst s).prog.Calls (fun z => c (.world z)) i)
    (hh : ∀ z, (c (.hash z)).toNat ≤ ch) : (S.crowded A pk).Calls c (k + m * (i + ch * nv)) :=
  calls_bind_upto e (fresher_short short) fun _ hy => (calls_forEach (fun _ _ => (verify_calls l hi hh ..).map) hy).bind (b := 0)
    fun _ => trivial
theorem Mark.sifted {cv ch cs cc c} (k : S.Mark o cv ch cs cc c) (cost : S.Costs o f i w r) (hp : S.PathCost o p)
    (fit : (S.fresher A).Fits o a h v n) (short : ∀ pk, Leaves (·.length ≤ m) (A pk)) :
    (S.sifted A).Calls c (U * cv + (a + ch * h + cv * v + (p + cv + i + cs) * n) + m * (i + (cc + f))) :=
  calls_bind_upto (P := fun r => r.2.length ≤ m) (k.simulated cost.inst hp fit)
    (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun pk _ =>
      leaves_map (Ring.leaves_via (fresher_short (short pk)) _) fun _ h => h)
    fun _ hy => (calls_forEach (fun _ _ => (k.checked cost.inst cost.F ..).map) hy).map
end Scheme
open Scheme
theorem crowdCounts : CrowdCounts := fun W K X M V Y _ _ _ _ S U A o f i w r p t np nv ns a h v n m c hp l fit => by
  have cl := fresher_fits c.root fit
  have k (k) := calls_closed c.F k (mark_world.sifted c hp cl fit.short) (mark_value.sifted S.costs_blank S.path_blank cl.blank fit.short)
  have hh := (mark_hash.sifted S.costs_blank S.path_blank cl.blank fit.short).mono (b := h) (by omega)
  have hc := (mark_check.sifted S.costs_blank S.path_blank cl.blank fit.short).mono (b := m) (by omega)
  refine ⟨⟨fun pk => (crowded_calls (ch := 0) l (cl.world pk) (fit.short pk) c.inst fun _ => le_rfl).mono (le_of_eq (by ring)),
      fun pk => (crowded_calls (i := 0) (ch := 1) l (cl.hash pk) (fit.short pk) (fun _ => .none _ _) fun _ => le_rfl).mono (by simp),
      fun pk => (crowded_calls (i := 0) (ch := 0) l (cl.value pk) (fit.short pk) (fun _ => .none _ _) fun _ => le_rfl).mono (by simp),
      fun pk => (crowded_calls (i := 0) (ch := 0) l (cl.prove pk) (fit.short pk) (fun _ => .none _ _) fun _ => le_rfl).mono (by simp)⟩,
    ⟨Prog.Calls.law fun k => Prog.Calls.map (calls_close_values k hh (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl),
      Prog.Calls.law fun k => Prog.Calls.map (calls_close_values k ((mark_sim.sifted S.costs_blank S.path_blank cl.blank fit.short).mono
        (by omega)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl),
      Prog.Calls.law fun k => Prog.Calls.map (calls_close_values k hc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl)⟩,
    fun j => Prog.Calls.map (((k j).1.mono (le_of_eq (by ring))).of_le fun c => by cases c <;> exact id),
    fun j => (k j).2.bind_le (fun _ => .pure _ 0) (le_of_eq (by ring)), fun j => (k j).2.bind_le (fun _ => .pure _ 0) (le_of_eq (by ring)),
    (calls_opened l c.F (mark_all.sifted c hp cl fit.short) hh hc Prod.fst
      fun r => ((∃ u ∈ r.2, ∃ f ∈ u.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·)).mono (le_of_eq (by ring))⟩
theorem gapCounts : GapCounts := fun W K X M V _ _ S U A o f i w r p t np nv ns a h v n l fit => by
  have right : Law.Calls Sum.isRight (S.gapR A) (h + np * n) := by
    have up0 {β : Type} (q : Prog W.Z W.R β) : Law.Calls Sum.isRight (up (R' := S.RZ) q) 0 := (calls_up q).law
    intro k _
    show Law.Calls _ (each U _ >>= _) _
    refine Law.calls_mono (Hop.calls_add (Prog.Calls.each fun _ => calls_up _).law fun pk => Hop.calls_add (n := h + np * n) ?_
      fun _ => Hop.calls_add (up0 _) fun _ => Hop.calls_add (up0 _) fun _ => Law.calls_map.2 (up0 _)) (show U * 0 + (h + np * n + (0 + (0 + 0))) ≤ _ by omega)
    have := Nizk.calls_serve (o' := Sum.isRight) Finset.univ ![Ask.onHash, Ask.onProve] ![1, np]
      (h := fun x (s : Unit) => (·, s) <$> S.member k pk x) (fun x s => Law.calls_map.2 ?_) (p := A pk) (m := ![h, n])
      (fun i _ => by fin_cases i; exacts [(fit.hash pk).law, (fit.prove pk).law]) ()
    · rw [serve_still] at this
      simpa using Law.calls_map.1 this
    cases x <;> simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Ask.onHash, Ask.onProve, Bool.toNat_false,
      Bool.toNat_true, mul_zero, add_zero, zero_add, mul_one]
    · exact (Prog.Calls.call _).law
    · exact (Prog.Calls.call _).law
    · exact up0 _
    · refine Law.calls_mono (Hop.calls_add (m := 0 + (0 + (0 + np))) (up0 _) fun _ => ?_) (by omega)
      split
      · exact Hop.calls_add (up0 _) fun _ => Law.calls_map.2 (Hop.calls_add (up0 _) fun _ => Hop.calls_add (up0 _) fun _ =>
          Nizk.calls_own (l.prove ..))
      · trivial
  refine ⟨fun c hp k => ?_, right, fun ε e => (correct W K X M V S U A).trans (e _ _ W.env _ _ right)⟩
  refine (Prog.Calls.each fun _ => calls_up' (c.F ..)).bind_le (b := a + 0 * h + f * v + (p + f + i + w) * n + (f + (i + w)))
    (fun pk => Prog.Calls.bind ?_ fun _ => (calls_up' (c.F ..)).bind fun _ => (calls_up' (c.inst _)).bind fun _ =>
      (calls_up' (c.wit ..)).map) (le_of_eq (by ring))
  have := calls_via_four (o' := Sum.elim o fun _ => false) (k₁ := 1) (k₂ := 0) (k₃ := f) (k₄ := p + f + i + w) (g := S.member k pk)
    (fun x => ?_) (fit.world pk) (fit.hash pk) (fit.value pk) (fit.prove pk)
  · simpa using this
  cases x <;> simp only [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero,
    zero_add, mul_one, one_mul]
  · exact .call _
  · exact .call _
  · exact calls_up' (c.F ..)
  · refine (calls_up' (hp ..)).bind_le (b := f + (i + (w + 0))) (fun _ => Prog.Calls.ite ?_ trivial) (by omega)
    exact (calls_up' (c.F ..)).bind fun _ => Prog.Calls.map ((calls_up' (c.inst _)).bind fun _ => (calls_up' (c.wit ..)).bind
      fun _ => Ring.calls_own ..)
end Vrf.Ring
