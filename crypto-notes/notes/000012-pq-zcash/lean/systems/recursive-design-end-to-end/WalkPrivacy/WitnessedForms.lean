import WalkPrivacy.CallListDefs
import Ledger.RingOnlyProofs
/-! Forms with witnesses of V2 to V6: roles of words, signed spends, what tx fixes (injective H). -/
namespace WalkPrivacy
open PrunedLedger
variable {P : Params} {H H' : Hash ℕ} {S : Scheme ℕ} {X Y : WForm}
def ValidForm (P : Params) (H : Hash ℕ) (Y : WForm) : Prop :=
  N1 P Y.toForm ∧ ∀ j < Y.eff.c, VCell P H (Y.inst P 0 j) (Y.v j)
theorem ValidForm.ringOnly (h : ValidForm P H Y) : RingOnly.Ring P H 0 Y :=
  ⟨h.1, fun j hj => let ⟨a, b, _, c, d⟩ := h.2 j hj; ⟨trivial, a, b, trivial, c, d⟩⟩
theorem ValidForm.loc (a : Agree H H' (Y.callsV P H)) (h : ValidForm P H Y) : ValidForm P H' Y := by
  have w := (RingOnly.ring_loc a 0).2 h.ringOnly
  have f := WForm.locV a
  have pb : H' .pub [Y.eff.id] = H .pub [Y.eff.id] := a (.pub, [Y.eff.id]) (by simp [WForm.callsV, Eff.calls])
  exact ⟨h.1, fun j hj => let ⟨_, a, b, _, c, d⟩ := w.2 j hj; ⟨a, b, ((f.w 0 j hj).v4 pb).2 (h.2 j hj).2.2.1, c, d⟩⟩

theorem rho_from_clear (hP : P.Ok) (hH : Inj H) (r : ValidForm P H Y) : ∀ j < Y.eff.c, ∃ i < Y.eff.c,
    (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H := by
  have h := r.ringOnly
  have hc := h.1.c_pos hP
  let good := fun j => ∃ i < Y.eff.c,
    (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
  have v4 := fun j hj => (r.2 j hj).2.2.1
  have clr : ∀ j < Y.eff.c, (Y.v j).clear → good j := by
    intro j hj hcl
    obtain ⟨a, b⟩ := (v4 j hj).2.2.2 hcl
    refine ⟨j, hj, hcl, a, ?_⟩
    simp only [WForm.grounds, WForm.ins, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
    rcases b with ⟨N, hN, e⟩ | ⟨b, e⟩
    · exact .inl ⟨N, ⟨j, hj, hN⟩, e.symm⟩
    · right; simp only [Form.inst] at b e; simp [b, e]
  have new0 : (Y.v 0).new := (v4 0 hc).1 (by simp [Form.inst])
  have up : ∀ j < Y.eff.c, (Y.v j).owed = false → good j := by
    intro j hj
    induction j with
    | zero => intro ho; apply clr 0 hj; simpa [Cell.owed, new0] using ho
    | succ j ih =>
      intro ho
      by_cases hcl : (Y.v (j+1)).clear = true
      · exact clr _ hj hcl
      simp [Cell.owed, hcl] at ho
      have e := (v4 _ hj).2.2.1 (by simp [ho.1])
      have p := h.prev_succ hH hj
      rw [p] at ho e
      have := ih (by omega) (by have := ho.2; simp only [WForm.op, Cell.opening] at this; simpa using this)
      simp only [good]; rw [e]; exact this
  have down : ∀ k j, j + k + 1 = Y.eff.c → good j := by
    intro k
    induction k with
    | zero =>
      intro j hj; apply up j (by omega)
      have := (v4 0 hc).2.1 new0
      rw [h.prev_zero hP hH, show Y.eff.c - 1 = j by omega] at this
      simp only [WForm.op, Cell.opening] at this; simpa using this
    | succ k ih =>
      intro j hj
      by_cases ho : (Y.v j).owed = false
      · exact up j (by omega) ho
      have hj' : j + 1 < Y.eff.c := by omega
      have p := h.prev_succ hH hj'
      have e := (v4 _ hj').2.2.1 (by
        intro hn; have := (v4 _ hj').2.1 hn
        rw [p] at this; simp only [WForm.op, Cell.opening] at this; simp_all)
      have := ih (j + 1) (by omega)
      simp only [good] at this ⊢; rw [e, p] at this; exact this
  intro j hj; exact down (Y.eff.c - j - 1) j (by omega)

theorem ValidForm.psi (hP : P.Ok) {t} (r : ValidForm P H Y) (ht : t ∈ Y.makes H) :
    ∃ j < Y.eff.c, (∃ s, t.ψ = H .pad [(Y.v j).ρ, s]) ∨ t.ψ = (Y.op P H j).desc H := by
  have hc := r.1.c_pos hP
  simp only [WForm.makes, WForm.outs, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton, Cell.mem_outs] at ht
  rcases ht with ⟨j, hj, _, _, s, _, e⟩ | rfl
  · exact ⟨j, hj, .inl ⟨s, e⟩⟩
  · exact ⟨Y.eff.c - 1, by omega, .inr (r.ringOnly.desc (by omega)).symm⟩

theorem overlap_same_cm (hP : P.Ok) (hH : Inj H) (hX : ValidForm P H X) (hY : ValidForm P H Y)
    (hs : SamePsi H X Y ∨ ∃ a ∈ X.eff.A, a ∈ Y.eff.A) :
    (∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id) := by
  have d : ∀ i j, (X.op P H i).desc H = (Y.op P H j).desc H → (X.v i).ρ = (Y.v j).ρ :=
    fun i j e => congrArg Opening.ρ ((Opening.desc_inj hH).1 e)
  have : ∃ i < X.eff.c, ∃ j < Y.eff.c, (X.v i).ρ = (Y.v j).ρ := by
    rcases hs with ⟨t, ht, t', ht', e⟩ | ⟨a, ha, ha'⟩
    · obtain ⟨i, hi, a⟩ := hX.psi hP ht
      obtain ⟨j, hj, b⟩ := hY.psi hP ht'
      refine ⟨i, hi, j, hj, ?_⟩
      rcases a with ⟨s, a⟩ | a <;> rcases b with ⟨s', b⟩ | b <;> rw [a, b] at e
      · simp [hH.eq] at e; exact e.1
      · simp [hH.eq, Opening.desc] at e
      · simp [hH.eq, Opening.desc] at e
      · exact d _ _ e
    · obtain ⟨i, hi, a⟩ := Eff.mem_A.1 ha
      obtain ⟨j, hj, b⟩ := Eff.mem_A.1 ha'
      exact ⟨i, hi, j, hj, d _ _ (by rw [hX.ringOnly.desc hi, hY.ringOnly.desc hj, a, b])⟩
  obtain ⟨i, hi, j, hj, e⟩ := this
  obtain ⟨i', _, _, a, ga⟩ := rho_from_clear hP hH hX i hi
  obtain ⟨j', _, _, b, gb⟩ := rho_from_clear hP hH hY j hj
  rw [a, b] at e; simp [hH.eq] at e
  rw [← e.2] at gb
  generalize (X.v i').g = g at *
  simp only [WForm.grounds, List.mem_append, List.mem_map] at ga gb
  rcases ga with ⟨N, hN, a⟩ | a <;> rcases gb with ⟨N', hN', b⟩ | b
  · exact .inl ⟨N, hN, N', hN', a.trans b.symm⟩
  · subst a; simp [Full.cm, Tri.cm, hH.eq] at b
  · subst b; simp [Full.cm, Tri.cm, hH.eq] at a
  · right; simp at a b; refine ⟨a.1, ?_⟩; have := a.2.symm.trans b.2; simpa [hH.eq] using this

/-- the role of a word: descriptor, nullifier, commitment or pad -/
theorem ValidForm.role (hP : P.Ok) (r : ValidForm P H Y) {v} (m : v ∈ words Y.toForm) :
    (v ∈ Y.eff.A ∧ ∃ a, v = H .cell a) ∨ (∃ N ∈ Y.ins, ∃ f, v = N.nf H f) ∨ (∃ t ∈ Y.makes H, v = t.cm H) ∨
      ∃ t ∈ Y.makes H, v = t.ψ ∧ ∃ a, v = H .pad a := by
  simp only [words, List.mem_append, List.mem_singleton] at m
  rcases m with m | m | rfl
  · obtain ⟨j, hj, e⟩ := Eff.mem_A.1 m
    exact .inl ⟨m, _, by rw [← e, ← r.ringOnly.desc hj]; rfl⟩
  · obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m
    rw [r.ringOnly.pairs hP] at hp
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    cases a with
    | spend N θ =>
      have : N ∈ Y.ins := List.mem_flatMap.2 ⟨j, hj, Cell.mem_ins.2 ⟨θ, ha⟩⟩
      rcases m with rfl | rfl <;> exact .inr (.inl ⟨N, this, _, rfl⟩)
    | out ak u θ κ s =>
      have : (⟨κ, H .pad [(Y.v j).ρ, s], u⟩ : Tri ℕ) ∈ Y.makes H := List.mem_append_left _
        (List.mem_flatMap.2 ⟨j, hj, Cell.mem_outs.2 ⟨ak, θ, s, ha, rfl⟩⟩)
      rcases m with rfl | rfl
      · exact .inr (.inr (.inl ⟨_, this, rfl⟩))
      · exact .inr (.inr (.inr ⟨_, this, rfl, _, rfl⟩))
  · exact .inr (.inr (.inl ⟨_, List.mem_append_right _ (.head _), (r.ringOnly.last hP).2.2.2⟩))

theorem ValidForm.not_tag (hP : P.Ok) (hH : Inj H) (r : ValidForm P H Y) {t a} (n : t = .co ∨ t = .pk) :
    H t a ∉ words Y.toForm := fun m => by
  rcases r.role hP m with ⟨-, b, e⟩ | ⟨N, -, f, e⟩ | ⟨x, -, e⟩ | ⟨x, -, -, b, e⟩ <;>
    rcases n with rfl | rfl <;> cases (hH.eq.1 e).1
theorem ValidForm.nf (hP : P.Ok) (hH : Inj H) (r : ValidForm P H Y) {N : Full ℕ} {f} (m : N.nf H f ∈ words Y.toForm) :
    ∃ N' ∈ Y.ins, N'.pk H = N.pk H := by
  rcases r.role hP m with ⟨-, b, e⟩ | ⟨N', i, f', e⟩ | ⟨x, -, e⟩ | ⟨x, -, -, b, e⟩
  rotate_left
  · have := (Full.mk_inj hH).1 ((Full.nf_inj hH).1 e).1
    exact ⟨N', i, (Full.pk_inj hH).2 ⟨this.2.1.symm, this.1.symm⟩⟩
  all_goals cases (hH.eq.1 e).1
theorem share (hP : P.Ok) (hH : Inj H) (hX : ValidForm P H X) (hY : ValidForm P H Y) {v} (a : v ∈ words X.toForm)
    (b : v ∈ words Y.toForm) :
    (∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N'.pk H = N.pk H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id) := by
  have l := fun c => (overlap_same_cm hP hH hX hY c).imp_left fun ⟨N, i, N', i', e⟩ =>
    (⟨N, i, N', i', by rw [(Full.cm_inj hH).1 e]⟩ : ∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N'.pk H = N.pk H)
  rcases hX.role hP a with ⟨m, c, e⟩ | ⟨N, i, f, rfl⟩ | ⟨x, m, e⟩ | ⟨x, m, g, c, e⟩
  rotate_left
  · exact .inl ⟨N, i, hY.nf hP hH b⟩
  all_goals rcases hY.role hP b with ⟨m', c', e'⟩ | ⟨N, i, f, e'⟩ | ⟨y, m', e'⟩ | ⟨y, m', g', c', e'⟩
  all_goals first
    | exact l (.inr ⟨v, m, m'⟩)
    | exact l (.inl ⟨x, m, y, m', g.symm.trans g'⟩)
    | exact l (.inl ⟨x, m, y, m', congrArg Tri.ψ ((Tri.cm_inj hH).1 (e.symm.trans e'))⟩)
    | cases (hH.eq.1 (e.symm.trans e')).1

/-- a spend under the key of an account was signed -/
theorem was_signed (hP : P.Ok) (hH : Inj H) (r : ValidForm P H Y) (w : Y.WitS P H S) {runs avk β} {N N' : Full ℕ}
    (ok : ∀ R ∈ runs, R.Ok P H) (nf : NoForgery H S runs avk Y) (o : N.Of H avk β) (i : N' ∈ Y.ins)
    (e : N'.pk H = N.pk H) : ∃ R ∈ runs, R.eff = Y.eff := by
  obtain ⟨j, hj, i⟩ := List.mem_flatMap.1 i
  obtain ⟨R, a, -, b, -⟩ := RingOnly.approval_needs_owner hP hH 0 Y runs avk β N 0 0 j r.ringOnly w ok nf (List.mem_range.1 hj)
    (.inl ⟨o, N', i, .inl e⟩)
  exact ⟨R, a, b⟩

/-- tx fixes signed data, actions, ρ and the change -/
theorem same_tx (hP : P.Ok) (hH : Inj H) (hX : ValidForm P H X) (hY : ValidForm P H Y) (e : X.eff.tx H = Y.eff.tx H) :
    X.eff = Y.eff ∧ X.racts = Y.racts ∧ X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w := by
  obtain ⟨a, -, -, -, -, b, -⟩ := RingOnly.approval_tx_binding hP hH 0 0 X Y hX.ringOnly hY.ringOnly e
  refine ⟨a, ?_, b.1, b.2.1⟩
  simp only [WForm.racts, ← a]; apply List.flatMap_congr; intro j hj
  have hj := List.mem_range.1 hj
  have h : X.op P H j = Y.op P H j := by
    rw [← Opening.desc_inj hH, hX.ringOnly.desc hj, hY.ringOnly.desc (a ▸ hj), a]
  simp only [WForm.op, Cell.opening, Opening.mk.injEq, Cell.rk, hH.eq, List.cons.injEq, true_and] at h
  obtain ⟨⟨-, h2⟩, h3, h4, -, -, -⟩ := h
  obtain ⟨h6, -⟩ := bArgs_inj (alpha_ne hH _ _ _ _) (alpha_ne hH _ _ _ _) h3
  have len : (X.v j).acts.length = (Y.v j).acts.length := by simpa using congrArg List.length h6
  have h8 := (List.append_inj h2 (by simpa using len)).1
  have : (X.v j).acts = (Y.v j).acts := by
    apply List.ext_getElem len; intro i a b
    rw [h4] at h6
    exact Act.ext' hH (by simpa [a, b] using congrArg (·[i]?) h8) (by simpa [a, b] using congrArg (·[i]?) h6)
  rw [this, h4]
end WalkPrivacy
