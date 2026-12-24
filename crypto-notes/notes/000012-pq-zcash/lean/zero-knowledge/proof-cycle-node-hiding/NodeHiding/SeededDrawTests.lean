import NodeHiding.NodeSeededDraws
import NodeHiding.NodeBoundInstances
import NodeHiding.IdealRows
/-! What the class term of col in seeded_ops counts; the terms can vanish; the patterns are needed; instances. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {Ω P V Rq Rq' Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ St Pt I J : Type} {cap : ℕ}

/-- With classes as defined, classes and bytes differ only if two children that are not the
same have equal bytes.  in = mk (id, root, data) (children's bytes). -/
theorem seeded_ops_same {Tm Sl Ob Dt : Type} (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
    {g : Side Ω P V Rq Rc Nm Str Os X cap} {ok} {st : X → St} {σ : I → St} {A} {s' : Rq' → I × J}
    (o : Ops g ok st σ A s') (kids : Tm → Sl → Ob ⊕ Tm) (out) (mk : Dt × (Sl → Ob) → X) (hmk : Function.Injective mk)
    (q q' : Rq) (t t' : Tm) (d d' : Dt) (bs bs') (m : Made kids out t bs) (m' : Made kids out t' bs')
    (e : g.inp q = mk (d, bs)) (e' : g.inp q' = mk (d', bs'))
    (h₁ : (o.s q).1 = (o.s q').1 ↔
      (g.name q, g.given R q, d, kids t, g.idx q) = (g.name q', g.given R q', d', kids t', g.idx q'))
    (h₂ : (o.s q).2 = (o.s q').2 ↔ g.os q = g.os q') :
    o.Differ R q q' → ∃ l, kids t l ≠ kids t' l ∧ bs l = bs' l := by
  have f : ∀ t bs, Made kids out t bs → ∀ t' bs', kids t = kids t' → Made kids out t' bs' → bs = bs' := by
    intro t bs m
    induction m with
    | mk t bs cs a _ c ih =>
      rintro t' bs' k ⟨_, _, cs', a', b', c'⟩
      funext l
      cases h : kids t l with
      | inl x => rw [a l x h, a' l x (k ▸ h)]
      | inr u => rw [c l u h, c' l u (k ▸ h), ih l u h u _ rfl (b' l u (k ▸ h))]
  refine fun D => by_contra fun n => D ?_
  have k : bs = bs' ↔ kids t = kids t' :=
    ⟨fun e => funext fun l => by_contra fun c => n ⟨l, c, congrFun e l⟩, fun k => f _ _ m _ _ k m'⟩
  rw [Prod.ext_iff (x := o.s q), h₁, h₂]
  simp only [Side.equal, Side.alike, Prod.mk.injEq, e, e', hmk.eq_iff, k]
  tauto

variable [Finite Nm] [Finite X] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
set_option synthInstance.maxSize 1024 in
/-- prf and col are 0 on ideal lines -/
theorem terms_vanish (s₀ : Tab Unit Os Unit D₁ D₂ 1) (g : Side Ω P V Rq Rc Nm _ Os X 1) (h : ∀ n, g.ty n = 2)
    (att : X → D₁ → D₂ → Rc) : g.prfs (idealRows s₀) att = 0 ∧ g.col (idealRows s₀) att = 0 := by
  have z : ∀ p : Law Bool, adv p p = 0 := fun p => by simp [adv]
  constructor
  · unfold Side.prfs prf prfI
    refine (congrArg₂ _ (congrArg₂ _ ((congrArg _ (ext_E fun f => ?_)).trans (z _)) (z _)) (z _)).trans (by norm_num)
    simp only [E_bind]
    rw [← E_unif_equiv (Equiv.curry _ _ _), ← E_unif_equiv (Equiv.curry Nm X _),
      ← E_inj (I := Nm × X) (ι := fun p => (p.1, ((none : Option (X → Tab Unit Os Unit D₁ D₂ 1)),
        (none : Option (X → Tab Unit Os Unit D₁ D₂ 1))), p.2)) fun a b e => by simpa [Prod.ext_iff] using e]
    simp only [Side.on, Side.given, Rows.keyed, h]; rfl
  · refine (E_congr _ fun ω => ?_).trans (E_const _ 0)
    exact (congrArg₂ _ (Pr_false _ fun F ⟨_, _, _, _, _, _, a, b⟩ => a b)
      (Pr_false _ fun F ⟨_, _, a⟩ => a (Function.injective_of_subsingleton _))).trans (add_zero _)

variable [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Tb] [Finite Key] [Nonempty Key]
/-- the premise on patterns is needed: alike on one side only, and the points tell the sides apart -/
theorem patterns_needed (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap)
    (inp' : Rq → X) (att : X → D₁ → D₂ → Rc) (pt : X → D₁ → Pt) (θ : Rc → Pt) (q₁ q₂ : Rq) {ν : ℝ}
    (hθ : ∀ x d d', θ (att x d d') = pt x d) (hν : ∀ p, ((unif D₁).Pr fun d => pt (inp' q₂) d = p) ≤ ν)
    (hA : ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (θ r₂ = θ r₁)))
    (a : g.alike R q₁ = g.alike R q₂) (i : g.idx q₁ = g.idx q₂) (n : inp' q₁ ≠ inp' q₂) :
    let g' : Side Ω P V Rq Rc Nm Str Os X cap := {g with inp := inp'}
    1 - ν - g'.prfs R att - g'.col R att ≤ adv (g.real R att) (g'.real R att) := by
  intro g'
  have b := seeded_share_points R g' att pt θ q₁ q₂ hθ hν hA fun e => n (congrArg (·.1.2.2) e)
  have c : (g.real R att).w true = 1 := by
    have := fun κ => (seeded_share_alike R g att κ q₁ q₂ i).1 a
    simp only [Side.real, hA, eval, Side.ans, hθ, fun κ => (this κ).2]
    simp [show g.inp q₁ = g.inp q₂ from congrArg (·.2.2) a, w_eq]
  exact le_trans (by linarith) (le_abs_self _)

/-- the toy node at the main sizes: a repeat, an alike request and children of different ids meet the
premises of seeded_swap_sided (pub = id) -/
theorem seeded_swap_instance (R : Rows Bool Unit Wd Dg Seed Sd Bool Tb Key D₁ D₂ 8) :
    ∃ (S : Setup K64 F192) (N : NodeFormat K64 F192 Bool K64 F192 (K64 × K64) (Fin 4 → K64) Unit 8)
      (dec : Bool → (Bool × K64) × Inp Bool K64 F192 F192 (K64 × K64)),
      (∃ b R₀ hn h, N = Toy.node b R₀ hn h) ∧ N.R.n false = 42 ∧ N.R.n true = 54 ∧ (∀ b, (dec b).2.1.map (·.id) = [b]) ∧
      N.ZSC S ∧ N.R.slots true ≠ [] ∧ dec false ≠ dec true ∧ ∀ guess : _ → _ → _ → Bool,
      let a : Asker Unit Unit Unit Bool _ Unit Unit Bool Bool := ⟨ret (), fun _ => .req false fun r =>
        .req false fun r' => .req true fun r'' => .done (guess r r' r''), id, fun _ => 0, fun _ => (), fun _ => ((), ()), id,
        fun b _ => b⟩
      let g := a.side (fun _ => (N.node S).two.res (true, 1)) 8
      (∀ b q, (dec (a.inp b q)).1 = (true, 1) ∧ N.R.Valid (true, 1) (dec (a.inp b q)).2) ∧
      (∀ q' q, ((g false).equal R (q', 0) = (g false).equal R (q, 0) ↔ (g true).equal R (q', 0) = (g true).equal R (q, 0)) ∧
        (g false).alike R (q', 0) = (g false).alike R (q, 0) ∧ (g true).alike R (q', 0) = (g true).alike R (q, 0)) ∧
      ((g false).A ()).Reqs 24 := by
  obtain ⟨S, N, t, -, z, n, n', o, o', dt, i, i', v, v'⟩ := toy_instance
  refine ⟨S, N, fun b => ((true, (1 : K64)), ([if b then o' else o], dt)), t, n, n', fun b => by cases b <;> simp [i, i'],
    z, fun e => ?_, fun e => ?_, fun guess =>
    ⟨fun b q => ⟨rfl, by cases b <;> assumption⟩, fun q' q => ⟨by simp [Side.equal, Side.alike, Side.given, Asker.side], rfl, rfl⟩,
      steps_reqs _ (List.finRange 8) _ 3 (by simp [Reqs])⟩⟩
  · have := v.2.1; rw [e] at this; cases this
  · simp only [Prod.mk.injEq, List.cons.injEq, if_true, Bool.false_eq_true, if_false] at e
    rw [e.2.1.1, i'] at i; cases i

/-- seeded_ops on a toy: an unseen step on the bit b feeds the last step; all premises hold, all terms vanish -/
theorem seeded_ops_instance (s₀) (guess : ZMod 2 × ZMod 2 → Bool) :
    let g : Bool → Side Unit Unit Unit (Bool × ZMod 2) _ Bool _ Unit (ZMod 2) 1 := fun b =>
      ⟨ret (), fun _ => .req (true, b.toNat) fun r => .req (false, r.2 * b.toNat) fun r' => .done (guess r'), id, fun _ => 2,
        Prod.fst, fun _ => (none, none), fun _ => (), fun _ => 0, Prod.snd⟩
    adv ((g false).real (idealRows s₀) (toyTwo.att ())) ((g true).real (idealRows s₀) (toyTwo.att ())) ≤ 0 := by
  intro g
  have ok : toyTwo.Ok (fun _ => unif _) (fun _ p => (unif _).map fun r => (p, r)) 0 0 :=
    ⟨fun _ i _ => by
      convert (DV.refl _).kl using 1; exact ext_E fun f => by simp only [toyTwo, E_map, E_unif_add],
    fun _ i d _ => by
      convert (DV.refl _).kl using 1
      exact ext_E fun f => by simp only [toyTwo, E_map, E_unif_add _ fun r => f (i + d, r)]⟩
  let o : ∀ b, Ops (g b) (fun _ => True) (fun _ => ()) (fun _ : Bool => ())
      (fun _ => .req () fun r' => .done (guess r')) fun _ => (false, ()) := fun b =>
    ⟨fun _ => .req ⟨(true, b.toNat), trivial⟩ fun r => .req ⟨(false, r.2 * b.toNat), trivial⟩ fun r' =>
        .done (some (guess r')), fun q => (q.1, ()),
      fun _ => .req _ _ _ _ rfl fun _ => .req _ _ _ _ rfl fun _ => .done _,
      fun _ => .inner _ _ _ trivial fun _ => .req _ _ _ _ rfl fun _ => .done _, fun _ => rfl⟩
  refine (seeded_ops (idealRows s₀) toyTwo ok le_rfl le_rfl (fun _ => True) (fun _ _ _ _ c => (c trivial).elim)
    (fun _ c => (c trivial).elim) (fun x => ((), x)) g rfl rfl _ _ (fun _ _ => (false, ())) o 2 (fun _ => rfl)
    (fun _ => by simp [Always]) (fun _ _ => by simp [o, Reqs]) fun _ => ⟨1, by simp [Reqs]⟩).trans (le_of_eq ?_)
  rw [Finset.sum_eq_zero fun b _ => ?_]; · simp
  have t := terms_vanish s₀ (g b) (fun _ => rfl) (toyTwo.att ())
  have f : (o b).fail (idealRows s₀) (toyTwo.att ()) = 0 :=
    (E_congr _ fun _ => Pr_false _ fun _ e => by cases e).trans (E_const _ 0)
  have c : (o b).col (idealRows s₀) (toyTwo.att ()) = 0 :=
    (E_congr _ fun _ => Pr_false _ fun _ ⟨q, m, q', m', e⟩ => e (by
      simp only [o, asked, List.mem_cons, List.not_mem_nil, or_false] at m m'
      rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> simp [o, g, Side.equal, Side.alike])).trans (E_const _ 0)
  exact (congrArg₂ _ (congrArg₂ _ f t.1) (congrArg₂ _ t.2 c)).trans (by norm_num)
end NodeHiding.HidingResults
