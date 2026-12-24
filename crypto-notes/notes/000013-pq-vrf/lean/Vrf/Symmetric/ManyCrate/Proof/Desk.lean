import Vrf.Symmetric.ManyCrate.Proof.Tables
import Vrf.Symmetric.Crate.Proof.Desk
/-! # The predictor's run beside real proofs, as a player against the proof system -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {m : ℕ} {α : Type}

theorem val_each {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (f : Fin m → Prog Q R α) : val g (each m f) = fun i => val g (f i) := by
  induction m with
  | zero => exact Subsingleton.elim ..
  | succ m ih =>
    show val g (f 0 >>= fun a => each m (fun i => f i.succ) >>= fun v => pure (Fin.cons (α := fun _ => α) a v)) = _
    rw [val_bind, val_bind, ih]; funext i; cases i using Fin.cases <;> rfl
abbrev Seeds (m : ℕ) := Fin m → Math.Bits 128 × Key
variable (n : ℕ) (k : Fin m → Key) (pk : Fin m → PK) (d : Fin m → Data)
def desk : (c : Oracle In u ⊕ (Fin m × In) ⊕ (Fin m × In) × Block) → List (Fin m × In) → Asking In u (Inner In u m c × List (Fin m × In))
  | .inl c, X => (·, X) <$> lifts c
  | .inr (.inl e), X => do
    let h ← pointOf (pk e.1) e.2; let s : St In := ⟨pk e.1, e.2, fn (k e.1) h, d e.1, h, ()⟩
    (fun π => ((s, π), e :: X)) <$> call (R := Tell In u) (.prove s ())
  | .inr (.inr g), X => (fun h => (decide (fn (k g.1.1) h = g.2), X)) <$> pointOf (pk g.1.1) g.1.2
def verdict (r : List ((Fin m × In) × Block) × List (Fin m × In)) : Asking In u Prop :=
  anyOf (r.1.take n) fun g => (fun h => g.1 ∉ r.2 ∧ fn (k g.1.1) h = g.2) <$> pointOf (pk g.1.1) g.1.2
def finder (t : Own In m) (A : Foe In u m) : Asking In u Prop := (watched pk t A).serve (desk k pk d) [] >>= verdict n k pk
abbrev allKeys (y : Seeds m) : World (Ans expand In) (V (params In u)) (Fin m → PK × Key) := each m fun i => commits (y i).2 (y i).1
abbrev allRead : World (Ans expand In) (V (params In u)) (Fin m → Data) := each m fun i => (frameOf In u).read (pk i)
attribute [local irreducible] NoDraw Law.Calls in
theorem quiet (y : Seeds m) : (NoDraw (allRead (In := In) (u := u) pk) ∧ Law.Calls (Sum.elim (fun _ => false) isSalt) (allRead (In := In) (u := u) pk) 0) ∧
    NoDraw (allKeys (In := In) (u := u) y) ∧ Law.Calls (Sum.elim (fun _ => false) isSalt) (allKeys (In := In) (u := u) y) 0 :=
  ⟨⟨Hop.noDraw_each fun _ => (frameOf In u).plain.1 _, Hop.calls_each (n := 0) fun _ => read_free isSalt 0 (fun _ => le_rfl) _⟩,
    Hop.noDraw_each fun _ => commits_plain _ _, Hop.calls_each (n := 0) fun _ => commits_free _ _ isSalt 0 fun _ => le_rfl⟩
def player [Fintype In] [Fintype (St In)] (A : Foe In u m) (y : Seeds m) : Asking In u Prop := do
  let c ← (allKeys y).via lifts; let d ← (allRead fun i => (c i).1).via lifts; let t ← sample (unif (Own In m))
  finder n (fun i => (y i).2) (fun i => (c i).1) d t A
def Wins (side : Table (Ans expand In)) (l : List ((Fin m × In) × Block)) (X : List (Fin m × In)) : Prop := ∃ g ∈ l.take n, g.1 ∉ X ∧ Good side k pk g
theorem law_verdict {σ : Type} {side} {H : (c : _) → σ → PMF (Tell In u c × σ)} (h : Sides side H) (r l) :
    lawWith H (verdict n k pk r) l = .pure (Wins n k pk side r.1 r.2, l) := by
  unfold verdict Wins
  induction r.1.take n with
  | nil => simp [anyOf, lawWith]
  | cons g G ih =>
    rw [anyOf, List.foldr_cons, lawWith_seq, lawWith_map, pointOf, lawWith_call, h, PMF.pure_map, PMF.pure_bind, lawWith_seq]
    erw [ih]
    simp [lawWith, Good]
theorem law_finder {σ : Type} {side} {H : (c : _) → σ → PMF (Tell In u c × σ)} (h : Sides side H) (t A l) :
    mean (lawWith H (finder n k pk d t A) l) (fun r => ind r.1) =
      mean (lawWith (fun c (τ : List (Fin m × In) × σ) => (lawWith H (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2)) (watched pk t A) ([], l))
        fun r => ind (Wins n k pk side r.1 r.2.1) := by
  rw [finder, lawWith_seq, lawWith_serve, mean_bind, mean_map]
  simp only [law_verdict n k pk h, mean_pure]

variable (sd : Fin m → Math.Bits 128) (side : Table (Ans expand In)) (ω : Ω (params In u)) (T : St In → Dg)
/-- Real proofs under the veil T. -/
def shut : (c : Ask (Hash In) (Z (params In u)) (St In) Unit) → List (St In) → PMF (Tell In u c × List (St In))
  | .other x, L => .pure (side x, L)
  | .hash z, L => .pure (tab (salts (fun s : St In => s ∉ L) T ω) z, L)
  | .prove s _, L => .pure ((holder sd s.pk.1).bind fun i => if Valid s (k i) then proofOf ω (k i) s else none, s :: L)
theorem veiled_shut [Fintype (St In)] (p : Asking In u Prop) :
    mean (fixed (Math.join side (tab ω)) ((veiled (P := params In u) p).via (proving (wit sd k) (ops _).prove))) ind =
      mean (unif (St In → Dg)) fun T => mean (lawWith (shut k sd side ω T) p []) fun r => ind r.1 := by
  erw [veiled, via_bind, via_sample, fixed_bind, Math.fixed_sample, mean_bind]
  refine mean_congr _ fun T _ => (congrArg (mean · ind) (Moves.fixed_served ..)).trans ((mean_map ..).trans ?_)
  congr 2; funext c L
  rcases c with x | z | s
  · rfl
  · rcases z with z | z | z
    · cases z <;> try rfl
      next s => by_cases a : s ∈ L <;> simp only [veilHost, veil, shut, tab, salts, a, if_true, if_false, not_true, not_false_iff] <;> rfl
    all_goals rfl
  · simp only [veilHost, shut]
    erw [via_bind, via_call, fixed_bind]
    simp only [proving, wit]
    rcases holder sd s.pk.1 with _ | i
    · exact PMF.pure_bind ..
    by_cases a : Valid s (k i) <;> simp only [a, if_true, if_false, Option.bind_some]
    · exact (congrArg (PMF.bind · _) ((fixed_own ..).trans (fixed_eq_val _ (noDraw_prove (say s) _)))).trans (PMF.pure_bind ..)
    · exact PMF.pure_bind ..
theorem shut_lifts (L c) (h : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (shut k sd side ω T) (lifts c) L = .pure (Math.join side (tab ω) c, L) := by
  rcases c with c | z
  · exact lawWith_call ..
  · exact (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, L)) (tab_salts ω _ _ z (by simpa using h)))
variable {k pk d side sd}
theorem acts (t : Own In m) (ok : ∀ e, Valid (st side k pk d e) (k e.1)) (hs : ∀ i, holder sd (pk i).1 = some i) :
    Acts Sum.isLeft (front pk t) (fun g => call (R := Inner In u m) (.inr (.inr g)))
      (fun c (τ : List (Fin m × In) × List (St In)) => (lawWith (shut k sd side ω T) (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun L => (L.map fun s => (s.1, s.2.x), L.map (·.2))) (Fit side k pk d) (veiledAns side ω k pk d t) (nextOf side k pk d) (Good side k pk) where
  keeps c L i := by unfold nextOf; split; exacts [List.forall_mem_cons.2 ⟨rfl, i⟩, i]
  still c L h := by rcases c with c | c; exacts [rfl, nomatch h]
  check g L := by simp [lawWith_call, desk, lawWith_map, pointOf, shut, PMF.pure_map, Good]; exact congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 Iff.rfl)
  host c L i := by
    have plain (c : Oracle In u) (h : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (fun c (τ : List (Fin m × In) × List (St In)) =>
        (lawWith (shut k sd side ω T) (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2))
        ((·, L) <$> call (R := Inner In u m) (.inl c)) (L.map fun s => (s.1, s.2.x), L.map (·.2)) =
        .pure ((Math.join side (tab ω) c, L), L.map fun s => (s.1, s.2.x), L.map (·.2)) := by
      rw [lawWith_map, lawWith_call, desk, lawWith_map, shut_lifts _ _ _ _ _ _ _ h]; simp [PMF.pure_map]
    rcases c with (c | z) | (e | a | p)
    · rcases c with c | (z | z); exact plain _ (by simp); swap; exact plain _ (by simp [isSalt])
      cases z <;> try exact plain _ (by simp [isSalt])
      next a =>
        simp only [front, veiledAns, nextOf]
        rcases e : L.find? _ with _ | s
        · rfl
        · have : s.2 ∈ L.map (·.2) := List.mem_map_of_mem (List.mem_of_find?_eq_some e)
          simp only [lawWith_map, lawWith_call, desk, lifts, shut, PMF.pure_map, tab, salts, this, Option.elim_some, not_true, if_false]
    · rfl
    · rfl
    · cases a with
      | corrupt => rfl
      | prove j x a =>
        have := ok (j, x)
        simp only [front, lawWith_map, lawWith_call, desk, pointOf, lawWith_call_seq, shut, PMF.pure_bind, PMF.pure_map, hs, Option.bind_some]
        erw [if_pos this]; rfl
    · exact p.elim

/-! ## Counts -/
abbrev wideI : Oracle In u ⊕ (Fin m × In) ⊕ (Fin m × In) × Block → Bool | .inr (.inl _) => false | _ => true
theorem watched_budget {A : Foe In u m} {q d h n} (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n)
    {p : _ → Bool} {x y z : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1) (hx : ∀ g, (p (.inr (.inr g))).toNat ≤ x) (hy : ∀ c, (p (.inl c)).toNat ≤ y)
    (hz : ∀ c, (p (.inr (.inl c))).toNat ≤ z) (pk t) :
    Budget wideI p 1 (watching (front pk t) (guess pk) (fun g => call (R := Inner In u m) (.inr (.inr g))) (A.tree pk) [])
      ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * h + z * n) := by
  refine budget_watching (check := fun g => call (R := Inner In u m) (.inr (.inr g))) x1 y1 (fun g => ⟨rfl, hx g, fun _ => trivial⟩) (fun c L hc => ?_) (fun c L hc => ?_) (hA.2 _)
    (by convert hn pk using 2 with c; cases c <;> rfl) _
  · have one (c : Oracle In u) : Reads wideI p (call (R := Inner In u m) (.inl c)) y := ⟨rfl, hy c, fun _ => trivial⟩
    rcases c with (c | z) | c; swap; exact ⟨pure _, trivial, rfl⟩; swap; cases hc
    rcases c with c | (z | z); exact ⟨_, one _, rfl⟩; swap; exact ⟨_, one _, rfl⟩
    cases z <;> try exact ⟨_, one _, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rcases List.find? _ L with _ | s; exacts [trivial, one _]
  · rcases c with c | (e | a | p); exact (hc rfl).elim; exact ⟨trivial, rfl⟩; swap; exact p.elim
    cases a; exacts [⟨⟨hz _, fun _ => trivial⟩, rfl⟩, ⟨trivial, rfl⟩]
end Vrf.Symmetric.AsconVrf.Owners
