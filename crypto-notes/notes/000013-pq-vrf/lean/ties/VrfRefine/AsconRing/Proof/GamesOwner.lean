import VrfRefine.AsconRing.Proof.GamesHonest
/-! # The owner's game -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Function Vrf.Ring Vrf.Ring.Code Vrf.Nizk MeasureTheory Vrf.Ring.Scheme
open Vrf.Core hiding table
open Vrf.Vole (val val_via val_bind val_map val_pure val_ite val_call fixed_eq_val)
section
variable {O : Vrf.Ideal.World} {K X M V Y B α : Type} (S : Vrf.Ring.Scheme O K X M V) (β : PMF B)
theorem reaches_eq [Fintype Y] [Nonempty Y] (Φ : Goal X V Y B) (A : S.Owner Y B) :
    S.reaches β Φ A = (S.hashes Y).Pr ((fun r => Φ r.2 (S.outputs r.1)) <$> (S.accepted A).serve (logged S β) []) := by
  rw [Scheme.reaches, owned_eq, Scheme.hashes, Env.Pr, ← Proof.law_aside, ← Env.Pr, Scheme.env, Vrf.Ring.rom_pr]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  have step (c : Act O.Z S.Z X V) (s : S.Real Y B) : (S.ownerLaw β S.blank ω c s).map (fun r => (r.1, r.2.1.2.1, r.2.1.1, r.2.2)) =
      Common.under (Common.under (both (O.g ω) S.ν) (keeps fun _ : X × V => unif Y)) (logged S β) c (s.1.2.1, s.1.1, s.2) := by
    rw [Common.under]
    cases c
    · simp only [ownerLaw, logged, PMF.pure_map, lawWith_map]; erw [lawWith_call, keeps_inl, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    · simp only [ownerLaw, logged, PMF.map_comp, lawWith_map]; erw [lawWith_call, keeps_inl, PMF.map_comp]; rfl
    · simp only [ownerLaw, logged, PMF.map_comp, Scheme.out, lawWith_map]; erw [lawWith_call, keeps_inr]
      rename_i x v
      rcases e : s.1.1 (x, v) with _ | y
      · rw [look_none e, ro_none _ e]; simp only [PMF.map_comp]; congr 1
      · rw [look_some e, ro_some _ e]; simp only [PMF.pure_map]; rfl
    · simp only [ownerLaw, logged, lawWith_pure, PMF.pure_map]
    · simp only [ownerLaw, logged, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  have := lawWith_abs (fun s : S.Real Y B => (s.1.2.1, s.1.1, s.2)) step (S.accepted A) ((fun _ => none, [], [], fun _ => none), fun _ => none)
  rw [aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, ← this, mean_map]
  rfl
theorem logged_lift (p : S.Base α) (e : List (Event X V Y B)) : (S.lift p).serve (logged S β) e = (·, e) <$> up p := by
  rw [Scheme.lift, serve_via, up, ← serve_still]
  congr 1; funext c e; cases c <;> exact serve_call ..
variable (t : (z : _) → S.Hashes Y z)
theorem fixed_forEach {Q γ σ : Type} {R : Q → Type} {h : (c : Q) → σ → Prog _ (S.Hashes Y) (R c × σ)} {f : γ → Prog Q R α} {v : γ → α}
    {P : σ → σ → Prop} (refl : ∀ e, P e e) (trans : ∀ a b c, P a b → P b c → P a c)
    (hf : ∀ a e, ∃ e', P e e' ∧ fixed t ((f a).serve h e) = .pure (v a, e')) (l : List γ) (e) :
    ∃ e', P e e' ∧ fixed t ((forEach l f).serve h e) = .pure (l.map v, e') := by
  induction l generalizing e with
  | nil => exact ⟨e, refl e, rfl⟩
  | cons a l ih =>
    obtain ⟨e₁, p₁, h₁⟩ := hf a e
    obtain ⟨e₂, p₂, h₂⟩ := ih e₁
    exact ⟨e₂, trans _ _ _ p₁ p₂, by
      simp only [forEach_cons, serve_seq, Vrf.Math.fixed_seq, h₁, h₂, PMF.pure_bind, serve_pure, Vrf.Math.fixed_pure, List.map_cons]⟩
theorem fixed_announce (l : List S.Sub) (e : List (Event X V Y B)) : ∃ e', fixed t ((forEach l S.announce).serve (logged S β) e) =
    .pure (l.map fun u => (u, t (.inr (u.x, u.v))), e') := by
  refine (fixed_forEach S t (P := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun u e => ?_) l e).imp fun _ => And.right
  obtain ⟨e', -, h⟩ := fixed_forEach S t (h := logged S β) (f := fun pk => S.act (Y := Y) (B := B) (.show pk)) (v := fun _ => ())
    (P := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun k e => ⟨_, trivial, rfl⟩) (S.T.keys u.ring) e
  exact ⟨_, trivial, by rw [announce, serve_seq, Vrf.Math.fixed_seq, h, PMF.pure_bind]; rfl⟩
/-- The verdict on a proof. -/
def passes (u : S.Sub) : Bool := val t (up (up (S.T.root u.ring).prog) >>= fun r => up (S.verify ⟨r, u.x, u.m, u.v⟩ u.π))
theorem fixed_accept (h : ∀ g, NoDraw (S.T.root g).prog) (h' : ∀ s π, NoDraw (S.verify s π)) (l : List (S.Sub × Y)) (e : List (Event X V Y B)) :
    fixed t ((forEach l S.accept).serve (logged S β) e) = .pure (l.map fun u => if passes S t u.1 then some u else none, e) := by
  obtain ⟨_, rfl, k⟩ := fixed_forEach S t (h := logged S β) (f := S.accept) (v := fun u => if passes S t u.1 then some u else none)
    (P := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans) (fun u e => ⟨e, rfl, by
      simp only [accept, serve_seq, logged_lift, serve_pure, Vrf.Math.fixed_seq, Vrf.Math.fixed_map, fixed_eq_val t (up_plain (up_plain (h _))),
        fixed_eq_val t (up_plain (h' ..)), PMF.pure_map, PMF.pure_bind, passes, val_bind]
      rfl⟩) l e
  exact k
theorem val_recut (b : Blocks S.RZ) (t : (z : _) → Two O.R b.Ans z) (g : (z : _) → Two O.R S.RZ z) (h : ∀ z, g (.inl z) = t (.inl z))
    (h' : ∀ z, g (.inr z) = val (fun y => t (.inr y)) (b.run z)) (s π) :
    val t ((S.recut b fun _ _ => pure ()).verify s (π, ())) = val g (S.verify s π) := by
  simp only [Scheme.verify, val_bind, up, own, val_via, val_call, val_pure, h, h', decide_true, Bool.and_true]
theorem val_check [Fintype K] [Nonempty K] (L : S.Listed) {c : (L.vrf Y).Claim} {y} (h : val t ((L.vrf Y).check c) = some y) :
    ∃ u, L.sub c = some u ∧ passes S t u ∧ y = t (.inr (u.x, u.v)) := by
  obtain ⟨l, x, m, π⟩ := c
  simp only [Vrf.Core.Ring.check] at h
  split at h
  · rename_i g v π e
    simp only [val_bind, val_ite] at h
    split at h
    · exact ⟨⟨g, x, m, v, π⟩, by simp [Listed.sub, e], by rwa [passes, val_bind], (Option.some.inj h).symm⟩
    · cases h
  · cases h
end
theorem keys_eq {S : Setup} [NeZero S.N] {ℓ X M} [Fintype X] {O l g} (e : (lastPlace S ℓ X M O).ring l = some g) :
    (S.coded ℓ X M O).T.keys g = l := spelled_eq e
variable {ω : setup.Outputs lanes In Bytes}
theorem owned_plain (s π) : NoDraw ((owned ω).verify s π) :=
  Hop.noDraw_bind (fun _ _ => trivial) fun _ => own_plain (Hop.noDraw_via
    (Hop.noDraw_bind ((setup.coded_lawful lanes In Bytes .none).plain ..) fun _ => trivial)
      fun _ => Hop.noDraw_map _ (Hop.noDraw_each fun _ _ => trivial))
theorem reaches_le {B} {c : strings.Code} {t : Tabs ω} (h : strings.Fits c (under t)) (β : PMF B) {Φ : Goal In Vrf.Ring.Block Out B} (hΦ : Φ.Grows) (A) :
    reaches c t β Φ A ≤ (Env.fixed t).Pr ((fun r => Φ r.2 ((owned ω).outputs r.1)) <$>
      ((owned ω).accepted (show Prog _ _ _ from List.filterMap (sub ω) <$> A)).serve (logged (owned ω) β) []) := by
  rw [reaches, accepted]
  erw [bind_map_left, serve_seq, serve_seq, _root_.map_bind, _root_.map_bind]
  refine (pr_after rfl id fun r _ => ?_).trans_eq (by rw [id_map])
  obtain ⟨e, k⟩ := fixed_announce (owned ω) β t (r.1.filterMap (sub ω)) r.2
  simp only [serve_seq, serve_map, serve_pure, Vrf.Math.fixed_map, Vrf.Math.fixed_seq, id]
  erw [k, PMF.pure_bind, PMF.pure_bind, fixed_accept (owned ω) β t (fun _ => trivial) owned_plain, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine pure_le (hΦ _ _ _ fun o ho => ?_)
  obtain ⟨d, m, j⟩ := List.mem_filterMap.1 ho
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 j
  obtain ⟨u, e₁, e₂, e₃⟩ := val_check design (under t) rings ((Wire.code_eq h (by rw [hy]; nofun)).symm.trans hy)
  let u' : (owned ω).Sub := ⟨u.ring, u.x, u.m, u.v, u.π, ()⟩
  have p : passes (owned ω) t u' := by
    refine Eq.trans ?_ e₂
    simp only [passes, val_bind, up, val_via]
    exact val_recut design _ _ _ (fun _ => rfl) (under_hash t) _ _
  refine List.mem_map.2 ⟨(u', y), List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨(u', y), List.mem_map.2
    ⟨u', List.mem_filterMap.2 ⟨d, m, by rw [sub, e₁]; rfl⟩, by rw [e₃]; rfl⟩, rfl⟩, if_pos p⟩, ?_⟩
  exact congrArg₂ (Output.mk · · y) (keys_eq (rings.sub_eq e₁).1) (rings.sub_eq e₁).2.1
theorem unbiased_of (s : Single) : Unbiased := fun ω u F hF B β A a h q k n => by
  intro A' A'' f
  obtain ⟨-, -, h₁, h₂⟩ := recutAnyKey _ _ _ _ _ _ _ _ design _ _ β A' blocks_exact fun _ _ => trivial
  refine ⟨h₂ _ _ _ _ _ _ _ f, fun L Φ hΦ => ?_⟩
  have m := (Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y))
    ((fun r => Φ r.2 ((owned ω).outputs r.1)) <$> ((owned ω).accepted A').serve (logged (owned ω) β) [])
  refine ⟨_, fun t => reaches_le (code_fits s (hF t)) β hΦ A, m.1, m.2.symm.trans_le ?_⟩
  rw [Env.Pr, ← hashes_random (owned ω) _ (fun _ => unif_inst) (fun _ => unif_inst) fun _ => unif_inst, ← Env.Pr, ← reaches_eq]
  have := ((codedAnyKey setup lanes In Bytes Out B .none small β A'' _ _ _ _ _ _ _ (h₂ _ _ _ _ _ _ _ f)).2 L).2 Φ
  simp only [nv_eq, Nat.cast_mul, Nat.cast_ofNat] at this
  exact (h₁ Φ hΦ).trans this
end VrfRefine.AsconRing
