import Vrf.Vole.Proof.Hide.Jobs
import Vrf.Vole.Proof.Hide.Until
/-! # One request for a proof -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
open scoped ENNReal
theorem via_patch_only {Z α : Type} {V : Z → Type} {H : Tab V} {p : Prog Z V α} (h : Only (H · = none) p) : p.via (patch H) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    show patch H z >>= _ = _
    rw [patch, h.1]; exact congrArg _ (funext fun b => ih b (h.2 b))
namespace Setup
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ} {n k : ℕ}
  {L : List (A.St × A.W)} {l : A.Sim} {log : Lg R X} {T : Tb R X} {O : A.Ω n → Tb R X} {s : A.St} {w : A.W}
/-- The sent part and the salt. -/
def salted (s : A.St) : Run X R (X.Sent × X.Salt) := A.O.nonce >>= fun a => (a, ·) <$> A.O.salt (A.U.st s) a
def whole (s : A.St) : Run X R (Option A.Full) := salted s >>= fun y => tail s y.1 y.2
theorem whole_eq : whole s = A.O.nonce >>= fun a => A.O.salt (A.U.st s) a >>= tail s a := by
  refine (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => ?_)
  exact bind_map_left ..
theorem salted_at : ζ.prove A.O (said s) (A.x s w) = salted s >>= fun y =>
    A.O.coins (A.U.st s) y.2 (A.x s w) >>= rest s w y.1 y.2 := by
  rw [prove_at]
  refine .symm ((LawfulMonad.bind_assoc ..).trans (bind_congr fun a => ?_))
  exact bind_map_left ..
theorem prove_salted {A : Setup R X} {s : A.St} {w : A.W} : A.O.prove (said s) (A.x s w) = salted s >>= fun y =>
    A.O.coins (A.U.st s) y.2 (A.x s w) >>= rest s w y.1 y.2 := salted_at (A := A)
theorem prove_same (hU : A.U.Direct A.x A.a) (h : A.U.rel s w) : (A.Γ.prove s w).Same (ζ.prove A.O (said s) (A.x s w)) := by
  show (sample (A.U.wit s w) >>= _).Same _
  rw [hU.wit s w h]; exact Prog.Same.sample_pure _ _
theorem once_derived (hc : A.co.Unkeyed) (o : A.co.once) : ∃ r, A.co = .derived r := by
  cases h : A.co <;> simp_all [Coins.once, Coins.Unkeyed]
theorem noDraw_salt (s r) : NoDraw (A.O.salt s r) := by
  show NoDraw (match A.sa with | .hashed => _ | .direct e => _ | .bare e => _)
  cases A.sa <;> first | trivial | exact noDraw_call _
theorem derived_eq {r} (h : A.co = .derived r) : A.O.nonce = pure r ∧
    ∀ σ, A.O.coins (A.U.st s) σ (A.x s w) = Prod.map A.e id <$> at' (coinsAt s w σ) := by
  obtain ⟨T', e, sa, co, sh, op, pa, Y, St, W, K, U, x, a, t⟩ := A
  cases h; exact ⟨rfl, fun _ => rfl⟩
theorem noDraw_at {r} (h : A.co = .derived r) : NoDraw (ζ.prove A.O (said s) (A.x s w)) := by
  rw [prove_at, (derived_eq (s := s) (w := w) h).1]
  exact noDraw_bind trivial fun _ => noDraw_bind (noDraw_salt ..) fun σ => noDraw_bind
    ((derived_eq h).2 σ ▸ noDraw_map _ (noDraw_call _)) fun _ => noDraw_rest ..
theorem noDraw_prove {A : Setup R X} {s : A.St} {w : A.W} {r} (h : A.co = .derived r) : NoDraw (A.O.prove (said s) (A.x s w)) :=
  noDraw_at (A := A) h
/-- A simulated proof that can occur on the tables g. -/
theorem mem_whole {g : Tables R X} {f} (h : some f ∈ (fixed g (whole s)).support) : ∃ y ∈ (fixed g (salted s)).support,
    ∃ plan i c o d, A.F.found plan = some (i, c) ∧ o ∈ (A.opening c).support ∧ Ran g s y.1 y.2 plan i c o d f := by
  obtain ⟨y, hy, h⟩ := (mem_fixed_bind g).1 h
  obtain ⟨plan, -, h⟩ := (mem_fixed_bind g).1 h
  refine ⟨y, hy, plan, ?_⟩
  rcases e : A.F.found plan with _ | ⟨i, c⟩ <;> rw [e] at h
  · cases (mem_fixed_val g (noDraw_pure _)).1 h
  obtain ⟨o, ho, h⟩ := (mem_fixed_bind g).1 h
  obtain ⟨d, -, h⟩ := (mem_fixed_bind g).1 h
  exact ⟨i, c, o, d, rfl, by simpa [sample, fixed] using ho, ran ((mem_fixed_val g (noDraw_body ..)).1 h).symm⟩
theorem mem_record {p : Run X R (Option A.Full)} {r} (hr : r ∈ (lawWith (ro Pt.law) (Nizk.record p log) T).support) {g}
    (e : Extends g r.2) : Extends g T ∧ r.1.1 ∈ (fixed g p).support := by
  refine mem_fixed_of_ro Pt.law (r := (r.1.1, r.2)) ?_ e
  rw [← Nizk.record_fst p log]; exact mem_lawWith_map.2 ⟨r, hr, rfl⟩
theorem mean_tail (a σ) (F : (Option A.Full × Lg R X) × Tb R X → ℝ≥0∞) :
    mean (lawWith (ro Pt.law) (Nizk.record (tail s a σ) log) T) F = mean A.F.plan fun plan =>
      (A.F.found plan).elim (F ((none, log), T)) fun y => mean (A.opening y.2) fun o => mean (unif S.Draws) fun d =>
        mean (lawWith (ro Pt.law) (Nizk.record (body s a σ plan y.1 y.2 o d) log) T) F := by
  have step {α : Type} (μ : PMF α) (f : α → Run X R (Option A.Full)) : mean (lawWith (ro Pt.law) (Nizk.record (sample μ >>= f) log) T) F =
      mean μ fun x => mean (lawWith (ro Pt.law) (Nizk.record (f x) log) T) F := mean_bind ..
  rw [tail, step]
  refine congrArg _ (funext fun plan => ?_)
  rcases A.F.found plan with _ | ⟨i, c⟩
  · exact mean_pure ..
  · simp only [step, Option.elim]
def adds (s : A.St) (w : A.W) (O : A.Ω n → Tb R X) (k : ℕ) (b : Option A.Full) (ω : A.Ω n) : Tb R X :=
  atop (O ω) (b.elim (fun _ => none) (entries s w · (ω.at k)))
variable [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hU : A.U.Direct A.x A.a) (hc : A.co.Unkeyed) (h : A.U.rel s w)
  (I : Inv n (k + 1) L l log T O) (f : firsts ((s, w) :: L) = (s, w) :: firsts L)
include hS hR hU hc h I f
theorem inv_new (r) (hr : r ∈ (lawWith (ro Pt.law) (Nizk.record (whole s) log) T).support) :
    Inv n k ((s, w) :: L) ((s, r.1.1.map (·.1)) :: l) r.1.2 r.2 (adds s w O l.length r.1.1) := by
  obtain ⟨g₀, e₀⟩ := exists_extends Pt.law r.2
  have sub : log ⊆ r.1.2 := lawWith_leaves (record_grows _ _) _ r hr
  have note (b) (e : r.1.1 = some b) : b.1.note = b.2.2.2.lab := by
    obtain ⟨_, -, _, _, _, _, _, -, -, q⟩ := mem_whole (e ▸ (mem_record hr e₀).2)
    rw [q.eq]
  refine ⟨record_covers _ _ I.cover r hr, by have := I.room; simp; omega, by rw [f, List.map_cons, I.align]; rfl,
    fun ω z hz => ?_, fun ω z hz e => ?_, fun ω ω' a => ?_, fun o j hj ω b g e e' => ?_⟩
  · rw [set_cons, ← I.ground ω z hz, adds]
    rcases r.1.1 with _ | b
    · rfl
    · refine congrArg (Option.or · _) ?_
      refine (congrArg (Option.or _) (atop_eq_none.2 ⟨by_contra fun c => (early_kind c).1 hz, by_contra fun c => ?_⟩)).trans Option.or_none
      obtain ⟨_, rfl⟩ := put_ne c; exact hz
  · rw [f]
    rcases atop_ne e with e | e
    · obtain ⟨j, hj, e⟩ := I.hid ω z hz e
      exact ⟨j, List.mem_append_right _ hj, e⟩
    · rcases eb : r.1.1 with _ | b <;> rw [eb] at e
      · exact (e rfl).elim
      · exact ⟨⟨s, w, b.1, l.length⟩, List.mem_cons_self,
          (entries_ne (note b eb) e).resolve_right fun c => hz (ground_ground c)⟩
  · rw [adds, adds, I.near ω ω' fun k hk => a k (by simp; omega), a _ (by simp)]
  · rcases eb : r.1.1 with _ | y <;> rw [eb] at b hj e'
    · exact (b (.inl ⟨_, List.mem_cons_self, rfl⟩)).elim
    rw [f] at hj
    have ap := I.apart f (fun _ _ => rfl) b
    rcases List.mem_cons.1 hj with rfl | hj
    · obtain ⟨ρ, hρ⟩ := once_derived hc o
      obtain ⟨x, hx, plan, i, c, op, d, hf, ho, q⟩ := mem_whole (eb ▸ (mem_record hr e).2)
      obtain ⟨a, b⟩ := q.rest hS hR (hU.holds s w h) hf ho e'.right
      have nd : NoDraw (salted s) := by
        rw [salted, (derived_eq (s := s) (w := w) hρ).1]; exact noDraw_map _ (noDraw_salt ..)
      show val g (ζ.prove A.O (said s) (A.x s w)) = some y.1.π
      rw [salted_at, val_bind, ← (mem_fixed_val g nd).1 hx]
      erw [val_bind, (derived_eq hρ).2, val_map, ← b]
      have := a (coinsAt s w x.2) _ ((congrFun (if_pos o) _).trans (update_self ..))
      erw [val_call, this]
      simp only [Prod.map, Equiv.apply_symm_apply, id]
    · refine I.again o j hj ω (fun c => b (bad_cons f sub (fun _ _ => rfl) c)) g (mem_record hr e).1
        (e'.left fun z c => by_contra fun c' => c (ap.2 z (entries_ne (note y eb) c')).2)
theorem le_new (φ : Option (Proof A.O) → Run X R Prop) : mean (unif _) (fun ω : A.Ω n => if bad L l log ω then 1 else sc Pt.law (A.Γ.prove s w >>= φ) (atop T (O ω))) ≤
    mean (lawWith (ro Pt.law) (Nizk.record (whole s) log) T) fun r => mean (unif (A.Ω n)) fun ω =>
      if bad ((s, w) :: L) ((s, r.1.1.map (·.1)) :: l) r.1.2 ω then 1 else
        sc Pt.law (φ ((r.1.1.map (·.1)).map (·.π))) (atop r.2 (adds s w O l.length r.1.1 ω)) := by
  have hk : l.length < n := by have := I.room; omega
  have re (F : A.Ω n → ℝ≥0∞) : mean (unif (A.Ω n)) F = mean (unif (A.Ω n)) fun ω =>
      mean (unif (A.Y.Rest × S.Left)) fun γ => F (update ω ⟨l.length, hk⟩ γ) := mean_unif_update _ F
  conv_rhs => enter [2, r]; rw [re]
  rw [mean_comm]
  refine mean_mono _ fun ω _ => ?_
  have near (γ) := fun i => at_update_lt ω hk γ (i := i)
  split
  · next b =>
    exact le_mean _ fun r hr => le_mean _ fun γ _ => by
      rw [if_pos (bad_cons f (lawWith_leaves (record_grows _ _) _ r hr) (near γ) b)]
  next b =>
  have free : Only (O ω · = none) (salted s) := by
    have : ∀ a r, O ω (.salt a r) = none := fun _ _ => by_contra fun c => by
      obtain ⟨j, -, ⟨_, e | e⟩ | ⟨-, e⟩ | (e | ⟨_, e⟩) | ⟨_, _, e⟩⟩ := I.owner c
      any_goals cases e
      obtain ⟨_, _, e, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; cases e
    exact only_bind only_nonce fun _ => only_map _ (only_salt this ..)
  rw [sc_same _ ((prove_same hU h).left φ), salted_at, LawfulMonad.bind_assoc, ← sc_patch, via_bind, via_patch_only free,
    sc_bind, ← Rounds.mean_record Pt.law _ log, whole, record_bind, mean_lawWith_seq]
  refine mean_mono _ fun y hy => ?_
  rw [sc_patch]
  erw [LawfulMonad.bind_assoc]
  refine (ahead s w y.1.1.1 y.1.1.2 φ (fun z => Logged y.1.2 z ∨ O ω z ≠ none)
    (fun z e => (atop_ne e).imp_left (record_covers _ _ I.cover y hy z)) hc).trans ?_
  rw [mean_tail]
  refine mean_mono _ fun plan _ => ?_
  rcases hf : A.F.found plan with _ | ⟨i, c⟩
  · exact le_mean _ fun γ _ => (if_pos (.inl ⟨_, List.mem_cons_self, rfl⟩)).ge
  refine mean_mono _ fun o ho => ?_
  refine (compare hS hR (hU.holds s w h) hf ho φ (k := l.length) y.2
    (fun r γ => bad ((s, w) :: L) ((s, r.1.map (·.1)) :: l) r.2 (update ω ⟨_, hk⟩ γ)) fun b L' γ c => ?_).trans (le_of_eq ?_)
  · have := I.apart f (near γ) c
    rwa [at_update] at this
  · simp only [adds, at_update, I.near ω _ (near _), Option.map_map]; rfl
end Setup
end Vrf.Vole
