import Vrf.Ring.Proof.HonestCalls
import Vrf.Ring.Proof.HonestForge
/-! # Counts of calls beside honest members -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {U : ℕ} {o : W.Z → Bool} {f i w r p t np nv ns a h v n q : ℕ}
theorem mark_all : S.Mark (U := U) o 1 0 0 0 (tOther (Sum.elim o fun _ => true)) :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem mark_world : S.Mark (U := U) o 0 0 0 0 (tOther (Sum.elim o fun _ => false)) :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem mark_value : S.Mark (U := U) (fun _ => false) 1 0 0 0 (tOther second) :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem mark_hash : S.Mark (U := U) (fun _ => false) 0 1 0 0 tHash :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem mark_sim : S.Mark (U := U) (fun _ => false) 0 0 1 0 tSim :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem mark_check : S.Mark (U := U) (fun _ => false) 0 0 0 1 tCheck :=
  ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem zkR_calls [Fintype K] [Nonempty K] {m : Nizk.Ask W.Z S.Z (S.St × S.C) S.Wit → Bool} {ch cp : ℕ} (mw : ∀ z, m (.other z) → o z)
    (mh : ∀ z, (m (.hash z)).toNat ≤ ch) (mp : ∀ s w, (m (.prove s w)).toNat ≤ cp) (c : S.Costs o f i w r) (hp : S.PathCost o p)
    {A : S.Attacker U Prop} (fit : A.Fits o a h v n) :
    (S.zkR A).Calls m (U * f + (a + ch * h + f * v + (p + f + i + w + cp) * n)) := by
  have pub {β : Type} {q : Prog W.Z W.R β} {k : ℕ} (e : q.Calls o k) : (S.asks q).Calls m k :=
    calls_via (fun z => (Prog.Calls.call _).mono (by have := mw z; revert this; cases m _ <;> cases o z <;> simp)) e
  rw [zkR_eq]
  refine Prog.Calls.sample_bind fun k => (Prog.Calls.each fun j => pub (c.F ..)).bind fun pk => ?_
  have := calls_via_four (o' := m) (k₁ := 1) (k₂ := ch) (k₃ := f) (k₄ := p + f + i + w + cp) (g := S.zkHost k pk) (fun x => ?_)
    (fit.world pk) (fit.hash pk) (fit.value pk) (fit.prove pk)
  · simpa using this
  cases x <;> simp only [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero,
    zero_add, mul_one, one_mul]
  · exact pub (Prog.Calls.call _)
  · exact (Prog.Calls.call _).mono (mh _)
  · exact pub (c.F ..)
  · refine (pub (hp ..)).bind_le (b := f + (i + (w + cp))) (fun _ => Prog.Calls.ite ?_ trivial) (by omega)
    exact (pub (c.F ..)).bind fun _ => (pub (c.inst _)).bind fun _ => (pub (c.wit ..)).bind fun _ =>
      ((Prog.Calls.call _).mono (mp ..)).map
theorem zkR_fits [Fintype K] [Nonempty K] {A : S.Attacker U Prop} (fit : A.Fits o a h v n) : (S.zkR A).Fits h n :=
  ⟨((zkR_calls (ch := 1) (cp := 0) (fun _ h => h) (fun _ => le_rfl) (fun _ _ => le_rfl) S.costs_blank S.path_blank fit.blank).mono
      (by omega)).law,
    ((zkR_calls (ch := 0) (cp := 1) (fun _ h => h) (fun _ => le_rfl) (fun _ _ => le_rfl) S.costs_blank S.path_blank fit.blank).mono
      (by omega)).law⟩
theorem flip_fits {A : S.Attacker U Prop} (fit : A.Fits o a h v n) : (S.flip A).Fits o a h v n :=
  ⟨fun pk => (fit.world pk).map, fun pk => (fit.hash pk).map, fun pk => (fit.value pk).map, fun pk => (fit.prove pk).map⟩
theorem calls_base {m : S.Ask U → Bool} {P : S.Base α} {k : ℕ} (e : P.Calls (Sum.elim (fun z => m (.world z)) fun z => m (.hash z)) k) :
    (S.base P).Calls m k := calls_via (fun c => by cases c <;> exact Prog.Calls.call _) e
theorem calls_up' {A B : Type} {R : A → Type} {R' : B → Type} {m : A ⊕ B → Bool} {P : Prog A R α} {k : ℕ}
    (e : P.Calls (fun z => m (.inl z)) k) : (up (R' := R') P).Calls m k := calls_via (fun _ => Prog.Calls.call _) e
variable [Fintype Y] [Nonempty Y] {A : S.Forger U Y}
theorem claimed_calls {m : S.Ask U → Bool} {k cv : ℕ} {pk} (e : (A pk).Calls (Sum.elim m fun _ => false) k)
    (hr : ∀ g, (S.T.root g).prog.Calls (fun z => m (.world z)) r) (hv : ∀ j x, (m (.value j x)).toNat ≤ cv) :
    (S.claimed A pk).Calls m (k + max r cv) := by
  refine calls_aside _ ((calls_serve (fun c l => ?_) e _).bind fun r => ?_)
  · rcases c with (z | z | ⟨j, x⟩ | ⟨j, root, p, x, m⟩) | a <;> exact (Prog.Calls.call _).map
  split
  · exact (calls_up' (calls_base (calls_up' (hr _)))).bind_le (fun _ => .pure _ 0) (by omega)
  · exact (calls_up' ((Prog.Calls.call _).mono (hv ..))).bind_le (b := 0 + (0 + 0)) (fun _ => (Prog.Calls.call _).bind fun _ =>
      (Prog.Calls.call _).bind fun _ => .pure _ 0) (by omega)
theorem claimed_fits (hr : ∀ g, (S.T.root g).prog.Calls o r) (fit : A.Fits o a h v n q) : (S.claimed A).Fits o (a + r) h (v + 1) n :=
  ⟨fun pk => (claimed_calls (cv := 0) (fit.world pk) hr fun _ _ => le_rfl).mono (by omega),
    fun pk => claimed_calls (r := 0) (cv := 0) (fit.hash pk) (fun _ => .none _ _) fun _ _ => le_rfl,
    fun pk => claimed_calls (r := 0) (cv := 1) (fit.value pk) (fun _ => .none _ _) fun _ _ => le_rfl,
    fun pk => claimed_calls (r := 0) (cv := 0) (fit.prove pk) (fun _ => .none _ _) fun _ _ => le_rfl⟩
omit [Fintype Y] [Nonempty Y] in
theorem verify_calls (l : S.Γ.Lawful t np nv ns) {m : S.Ask U → Bool} {ch : ℕ}
    (hi : ∀ s, (S.inst s).prog.Calls (fun z => m (.world z)) i) (hh : ∀ z, (m (.hash z)).toNat ≤ ch) (s π) :
    (S.base (S.verify s π)).Calls m (i + ch * nv) :=
  calls_base ((calls_up' (hi _)).bind fun _ => Prog.Calls.via (fun z => (Prog.Calls.call _).mono (by simpa using hh z))
    (calls_plain (l.plain ..) (l.verify ..)))
theorem judged_fits (hi : ∀ s, (S.inst s).prog.Calls o i) (hr : ∀ g, (S.T.root g).prog.Calls o r) (l : S.Γ.Lawful t np nv ns)
    (fit : A.Fits o a h v n q) : (S.judged A).Fits o (a + r + i) (h + nv) (v + 1) n :=
  have c := claimed_fits hr fit
  ⟨fun pk => (c.world pk).bind_le (fun _ => (verify_calls (ch := 0) l hi (fun _ => le_rfl) ..).bind fun _ => .pure _ 0) (by omega),
    fun pk => (c.hash pk).bind_le (fun _ => (verify_calls (i := 0) (ch := 1) l (fun _ => .none _ _) (fun _ => le_rfl) ..).bind
      fun _ => .pure _ 0) (by omega),
    fun pk => (c.value pk).bind_le (fun _ => (verify_calls (i := 0) (ch := 0) l (fun _ => .none _ _) (fun _ => le_rfl) ..).bind
      fun _ => .pure _ 0) (by omega),
    fun pk => (c.prove pk).bind_le (fun _ => (verify_calls (i := 0) (ch := 0) l (fun _ => .none _ _) (fun _ => le_rfl) ..).bind
      fun _ => .pure _ 0) (by omega)⟩
theorem Mark.opening {cv ch cs cc m} (k : S.Mark o cv ch cs cc m) (c : S.Costs o f i w r) (hp : S.PathCost o p)
    (fit : (S.claimed A).Fits o a h v n) :
    (S.opening A).Calls m (U * cv + (a + ch * h + cv * v + (p + cv + i + cs) * n) + (i + (cc + f))) :=
  (k.simulated c.inst hp fit).bind fun _ => (k.checked c.inst c.F ..).map
omit [Fintype Y] [Nonempty Y] in
theorem calls_close_values {P : S.Sim _ (Vals U X V) α} (k : Fin U → K) {m : Try W.Z S.Z (S.St × S.C) S.Pf → Bool} {m' N}
    (e : P.Calls m' N) (h₀ : ∀ z, m (.other z) = false) (h₁ : ∀ z, m (.hash z) = m' (.hash z))
    (h₂ : ∀ s, m (.simulate s) = m' (.simulate s)) (h₃ : ∀ s π, m (.check s π) = m' (.check s π)) (h₄ : m .guesses = false) :
    (S.close (S.values k) P).Calls m N := by
  refine calls_via (fun c => ?_) e
  rcases c with (z | x) | z | s | ⟨s, π⟩ | _
  · exact .call_zero (h₀ _) _
  · exact calls_via_none (fun _ => .call_zero (h₀ _) _) ..
  · exact h₁ z ▸ .call _
  · exact h₂ s ▸ .call _
  · exact h₃ s π ▸ .call _
  · exact .call_zero h₄ _
variable [Fintype K] [Nonempty K]
theorem forgeExt_fits (fit : A.Fits o a h v n q) : (S.forgeExt A).Fits h n 1 := by
  have c := (claimed_fits (r := 0) (o := fun _ => false) (fun _ => .none _ _)
    ⟨fun pk => (Prog.Calls.none _ 0).of_le fun x => by rcases x with (x | x | x | x) | x <;> simp [Ask.onWorld],
      fit.hash, fit.value, fit.prove, fit.out⟩)
  refine ⟨Prog.Calls.law fun k => ?_, Prog.Calls.law fun k => ?_, Prog.Calls.law fun k => ?_⟩
  · exact Prog.Calls.map (calls_close_values k ((mark_hash.opening S.costs_blank S.path_blank c).mono (by omega)) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl)
  · exact Prog.Calls.map (calls_close_values k ((mark_sim.opening S.costs_blank S.path_blank c).mono (by omega)) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl)
  · exact Prog.Calls.map (calls_close_values k ((mark_check.opening S.costs_blank S.path_blank c).mono (by omega)) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl)
omit [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K] in
/-- With the members' keys in hand, each value costs one evaluation. -/
theorem calls_closed {P : S.Sim _ (Vals U X V) α} (hf : ∀ k a, (S.F k a).prog.Calls o f) (k : Fin U → K) {N N' : ℕ}
    (e : P.Calls (tOther (Sum.elim o fun _ => false)) N) (e' : P.Calls (tOther second) N') :
    (S.close (S.values k) P).Calls (tOther o) (N + f * N') ∧ (closeWorld (S.values k) (S.inside true P)).Calls o (N + f * N') := by
  refine ⟨calls_via_pair (fun c => ?_) e e', calls_via_pair (c₁ := Sum.elim o fun _ => false) (c₂ := second) (fun c => ?_)
    (S.calls_inside true (e.of_le fun c => by cases c <;> exact id)) (S.calls_inside true (e'.of_le fun c => by cases c <;> exact id))⟩
  · rcases c with (z | x) | z | s | ⟨s, π⟩ | _
    · exact .call _
    · exact (calls_via (o' := tOther o) (h := fun z => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.other z)) (fun _ => .call _)
        (hf (k x.1) x.2)).mono (show f ≤ 0 + f * 1 by omega)
    all_goals exact .call_zero rfl _
  · rcases c with z | x
    · exact .call _
    · exact (hf ..).mono (by simp)
end Scheme
open Scheme
theorem secretCounts : SecretCounts := fun W K X M V _ _ S U A o f i w r p t np nv ns a h v n c hp l fit =>
  ⟨zkR_fits fit, (zkR_calls (ch := 0) (cp := 0) (fun _ h => h) (fun _ => le_rfl) (fun _ _ => le_rfl) c hp fit).mono (le_of_eq (by ring)),
    (calls_opened (h := h) (c := 0) l c.F (mark_all.simulated c.inst hp fit)
      ((mark_hash.simulated S.costs_blank.inst S.path_blank fit.blank).mono (by omega))
      ((mark_check.simulated S.costs_blank.inst S.path_blank fit.blank).mono (by omega)) Prod.fst fun r => (r.2 ∨ ·)).mono
      (le_of_eq (by ring)), flip_fits fit⟩
theorem forgeCounts : ForgeCounts := fun W K X M V Y _ _ _ _ S U A o f i w r p t np nv ns a h v n q c hp l fit => by
  have cl := claimed_fits c.root fit
  have k (k) := calls_closed c.F k (mark_world.opening c hp cl) (mark_value.opening S.costs_blank S.path_blank cl.blank)
  refine ⟨judged_fits c.inst c.root l fit, forgeExt_fits fit,
    fun j => Prog.Calls.map (((k j).1.mono (le_of_eq (by ring))).of_le fun c => by cases c <;> exact id),
    fun j => (k j).2.bind_le (fun _ => .pure _ 0) (le_of_eq (by ring)), fun j => (k j).2.bind_le (fun _ => .pure _ 0) (le_of_eq (by ring)),
    (calls_opened (h := h) (c := 1) l c.F (mark_all.opening c hp cl)
      ((mark_hash.opening S.costs_blank S.path_blank cl.blank).mono (by omega))
      ((mark_check.opening S.costs_blank S.path_blank cl.blank).mono (by omega)) Prod.fst
      fun r => ((∃ f ∈ r.2.2.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·)).mono (le_of_eq (by ring))⟩
theorem secretBound : SecretBound := fun W K X M V _ _ _ _ _ S U A o a h v n ε fit hid => by
  have h1 := hid _ _ W.env _ _ _ (zkR_fits fit)
  have h2 := hid _ _ W.env _ _ _ (zkR_fits (flip_fits fit))
  have := secret W K X M V S U A
  have := le_max_left (prf S.F (S.prfR A)) (prf S.F (S.prfR (S.flip A)))
  have := le_max_right (prf S.F (S.prfR A)) (prf S.F (S.prfR (S.flip A)))
  rw [abs_sub_le_iff]; unfold Scheme.env at *; constructor <;> linarith [‹_ ∧ _›.1, ‹_ ∧ _›.2]
theorem forgeBound : ForgeBound := fun W K X M V Y _ _ _ _ _ _ _ S U A o t np nv ns a h v n q ε ε' l fit hid ext => by
  have b : A.Fits (fun _ => false) 0 h v n q :=
    ⟨fun pk => (Prog.Calls.none _ 0).of_le fun x => by rcases x with (x | x | x | x) | x <;> simp [Ask.onWorld],
      fit.hash, fit.value, fit.prove, fit.out⟩
  have h1 := hid _ _ W.env _ _ _ (zkR_fits (judged_fits S.costs_blank.inst S.costs_blank.root l b))
  have h2 := ext _ _ _ W.env _ _ _ _ (forgeExt_fits fit)
  have := unforgeable W K X M V Y S U A q fit.out
  unfold Scheme.env at *; linarith
end Vrf.Ring
