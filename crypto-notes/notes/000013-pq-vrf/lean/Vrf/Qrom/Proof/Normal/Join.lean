import Vrf.Qrom.Statement.Checked
import Vrf.Qrom.Proof.Damp.Counts
import Quantum.Proof.BuiltSame
import Common.Tools.Same
/-! # A prober or finder that a challenger serves is the one of the joined game -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Common Quantum Quantum.Puncture Matrix
variable {Q G G' α β β' γ γ' δ σ τ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {S : Regs}

theorem alike_leaves {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) {f f' : α → Prog Q R β} (e : ∀ a, P a → Alike (f a) (f' a)) :
    Alike (p.bind f) (p.bind f') := by
  induction p with
  | ret a => exact e a u
  | draw l k ih => exact .draw l fun b _ => ih b (u b)
  | ask x k ih => exact .ask x fun r => ih r (u r)
section Rel
variable (g : (y : G) → τ → Prog G' RG' (RG y × τ)) (fin : β → τ → Prog G' RG' δ) (fin' : β' → Prog G' RG' δ)
/-- The tree T under the host g from the state u, and then fin, acts as the tree T' and then fin'. -/
def Moved (T : Tree S G RG β) (u : τ) (T' : Tree S G' RG' β') : Prop :=
  ∀ ψ, Alike (((T.shadow ψ).serve g u).bind fun r => fin r.1 r.2) ((T'.shadow ψ).bind fin')
variable {g fin fin'} {u : τ}
theorem Moved.ret {b b'} (e : fin b u = fin' b') : Moved g fin fin' (.ret b : Tree S G RG β) u (.ret b') := fun _ =>
  (congrArg (Alike · _) e).mpr (.refl _)
theorem Moved.draw {p : PMF γ} {k : γ → Tree S G RG β} {k'} (e : ∀ b ∈ p.support, Moved g fin fin' (k b) u (k' b)) :
    Moved g fin fin' (.draw p k) u (.draw p k') := fun ψ => .draw p fun b hb => e b hb ψ
theorem Moved.act {m op} {k : Fin (m + 1) → Tree S G RG β} {k'} (e : ∀ i, Moved g fin fin' (k i) u (k' i)) :
    Moved g fin fin' (.act m op k) u (.act m op k') := fun _ => .draw _ fun i _ => e i _
theorem Moved.layer {l f f'} {k : Tree S G RG β} {k'} (st : ∀ x, Stays g (f x)) (ef : ∀ x, f' x = Prod.fst <$> (f x).serve g u)
    (e : Moved g fin fin' k u k') : Moved g fin fin' (.layer l f k) u (.layer l f' k') := fun ψ => by
  rw [serve_layer st, shadow_layer, Law.bind_assoc, funext ef]
  exact .bind_right _ fun v => e _
theorem Moved.after {P : γ × τ → Prop} {p : Prog G RG γ} (lv : Leaves P (p.serve g u)) (m : γ × τ → γ') {k : γ → Tree S G RG β} {k'}
    (e : ∀ r, P r → Moved g fin fin' (k r.1) r.2 (k' (m r))) : Moved g fin fin' (after p k) u (after (m <$> p.serve g u) k') := fun ψ => by
  rw [shadow_after, shadow_after, Law.serve_bind, Law.map_bind, Law.bind_assoc, Law.bind_assoc]
  exact alike_leaves lv fun r hr => e r hr ψ
theorem fst_nest (h : (x : Q) → σ → Prog G RG (R x × σ)) (f : Prog Q R γ) (s) :
    Prod.fst <$> f.serve (Law.nest h g) (s, u) = Prod.fst <$> (Prod.fst <$> f.serve h s).serve g u := by
  simp only [Law.serve_serve, Quantum.serve_map, Functor.map_map]
end Rel

variable {g : (y : G) → τ → Prog G' RG' (RG y × τ)} {Inv : τ → Prop} {o c c' : Q → Bool} {a : G → Bool} {a' : G' → Bool} {k k' : ℕ}
  (pg : Law.Pointwise a a' k' g)
include pg
theorem moved_probe {h : (x : Q) → σ → Prog G RG (R x × σ)} (ph : Law.Pointwise o a k h)
    (step : ∀ x s u, Inv u → Leaves (fun r => Inv r.2) ((h x s).serve g u)) {fin : _ → τ → Prog G' RG' δ} {fin'}
    (e₀ : ∀ u, fin none u = fin' none) (e₁ : ∀ x s u, Inv u → fin (some (x, s)) u = fin' (some (x, s, u)))
    {t : Tree S Q R α} {q d n} (ht : t.Caps c' (Law.Plain o · 1) q d n) (s u i) (iv : Inv u) :
    Moved g fin fin' (probe h c t s i) u (probe (Law.nest h g) c t (s, u) i) := by
  induction t generalizing s u i q d n with
  | ret a => exact .ret (e₀ u)
  | draw p k ih => exact .draw fun b hb => ih b (ht b hb) s u i iv
  | ask x k ih =>
    simp only [probe]; split_ifs
    exacts [.ret (e₁ x s u iv), .after (step x s u iv) _ fun r hr => ih _ (ht.2 _) _ _ _ hr]
  | act m op k ih => exact .act fun j => ih j (ht.2 j) s u i iv
  | layer l f k ih =>
    simp only [probe]; cases l.toList[i]? with
    | none => exact .layer (fun x => stays_plain pg (plain_served ph (ht.1 x) s)) (fun x => fst_nest h _ s) (ih ht.2.2.2 s u _ iv)
    | some v =>
      refine .act fun n => .ret ?_
      cases (Finset.toList _).head? with
      | none => exact e₀ u
      | some z => simp only [Option.bind_some]; cases f (z.1 v); exacts [e₀ u, e₀ u, e₁ _ s u iv]
variable {h : Bool → (x : Q) → σ → Prog G RG (R x × σ)} (ph : ∀ b, Law.Pointwise o a k (h b))
include ph
theorem stays_host (b) {x} (ox : o x) (s) : Stays g (h b x s) := by
  obtain ⟨f, p, e⟩ := ph b x s ox
  rw [e]; exact stays_plain pg ((plain_map _).2 p)
theorem serve_pick (s u) : ∀ L : List Q, (∀ x ∈ L, o x) →
    (Damp.pick h s L).serve g u = (·, u) <$> Damp.pick (fun b => Law.nest (h b) g) (s, u) L
  | [], _ => rfl
  | x :: L, hL => by
    have ox := hL x (by simp)
    simp only [Damp.pick, Common.serve_seq, Law.nest, bind_map_left, _root_.map_bind]
    rw [stays_host pg ph false ox s u, bind_map_left, bind_map_left, bind_map_left, bind_map_left]
    refine bind_congr fun r => ?_
    rw [stays_host pg ph true ox s u, bind_map_left, bind_map_left, bind_map_left, bind_map_left]
    refine bind_congr fun r' => ?_
    dsimp only; split_ifs
    exacts [serve_pick s u L fun y hy => hL y (by simp [hy]), rfl]
theorem moved_damp (step : ∀ x s u, Inv u → Leaves (fun r => Inv r.2) ((h false x s).serve g u)) {fin : _ → τ → Prog G' RG' δ} {fin'}
    (e₀ : ∀ u, fin none u = fin' none) (e₁ : ∀ b x s u, Inv u → fin (some (b, x, s)) u = fin' (some (b, x, s, u))) (p : ℝ)
    {t : Tree S Q R α} {q d n} (ht : t.Caps c' (Law.Plain o · 1) q d n) (s u) (iv : Inv u) :
    Moved g fin fin' (Damp.damp h o p t s) u (Damp.damp (fun b => Law.nest (h b) g) o p t (s, u)) := by
  have still (b) {x} (ox : o x) (s u) : Leaves (fun r => r.2 = u) ((h b x s).serve g u) := by
    rw [stays_host pg ph b ox s u]; exact Hop.leaves_map _ fun _ => rfl
  induction t generalizing s u q d n with
  | ret a => exact .ret (e₀ u)
  | draw p k ih => exact .draw fun b hb => ih b (ht b hb) s u iv
  | ask x k ih =>
    simp only [Damp.damp]; split_ifs with ox
    · refine .after (still false ox s u) _ fun r hr => ?_
      obtain ⟨r, v⟩ := r; obtain rfl : u = v := hr.symm
      refine .after (still true ox s u) _ fun r' hr => ?_
      obtain ⟨r', v⟩ := r'; obtain rfl : u = v := hr.symm
      dsimp only; split_ifs
      exacts [ih _ (ht.2 _) _ _ iv, .ret (e₁ _ x s u iv)]
    · exact .after (step x s u iv) _ fun r hr => ih _ (ht.2 _) _ _ hr
  | act m op k ih => exact .act fun j => ih j (ht.2 j) s u iv
  | layer l f k ih =>
    refine .act fun _ => .layer (fun x => stays_plain pg (plain_served (ph _) (ht.1 _) s)) (fun x => fst_nest _ _ s)
      (.act fun _ => .act fun j => ?_)
    match j with
    | 0 => exact ih ht.2.2.2 s u iv
    | 1 =>
      refine .act fun n => ?_
      have e := serve_pick pg ph s u _ (Damp.marked (l := l) ht.1 (Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = n).toList)
      have := Moved.after (S := Phases.twin S) (g := g) (fin := fin) (fin' := fin') (P := fun r => r.2 = u)
        ((congrArg (Leaves _) e).mpr (Hop.leaves_map _ fun _ => rfl)) Prod.fst (k := fun r => .ret (r.map (true, ·, s))) (k' := fun r => .ret (r.map (true, ·, s, u)))
        fun r hr => .ret (by rw [hr]; cases r.1; exacts [e₀ u, e₁ _ _ s u iv])
      rwa [e, Functor.map_map, id_map'] at this
omit pg ph
/-- A challenger around a reduction's circuit, against the circuit of the joined game. -/
theorem law_moved {Z J κ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (E : Env G' RG') {first : Prog G' RG' (J × τ)} {P}
    (lv : Leaves P first) (ω : PMF κ) (T : κ → J → Tree S (G ⊕ Z) (Two RG V) β) (m : J × τ → γ) (T' : κ → γ → Tree S _ _ β')
    (win : β → τ → Prog G' RG' δ) (fin') (e : ∀ j y, P y → Moved (beside g) (fun b u => up (win b u)) fin' (T j y.1) y.2 (T' j (m y))) (ψ) :
    E.law (first >>= fun y => (aside ν ((Tree.draw ω (T · y.1)).shadow ψ)).serve g y.2 >>= fun r => win r.1 r.2) =
      E.law (aside ν ((Tree.draw ω fun j => after (m <$> up first) (T' j)).shadow ψ >>= fin')) := by
  have one (j) : aside ν ((after (m <$> up first) (T' j)).shadow ψ >>= fin') =
      first >>= fun y => aside ν ((T' j (m y)).shadow ψ >>= fin') := by
    rw [shadow_after, Law.map_bind, bind_eq, Law.bind_assoc, aside_up_bind]; rfl
  refine Eq.trans ?_ (congrArg (fun k => E.law (.draw ω k)) (funext one)).symm
  refine Prog.Same.env_law (.trans (.of_alike ?_) (Prog.Same.sample_comm ω first _).symm) E
  refine alike_leaves lv fun y hy => ?_
  rw [aside_serve, bind_eq, ← aside_bind_up]
  exact .draw ω fun j _ => Alike.aside ν (e j y hy ψ)
end Vrf.Qrom.Normal
